import SpecKit

/-!
# redundant_flight_control_computer: `determine_flight_control` as rules

Python: see ../model.py. Statuses are "operational"/"degraded"/"failed", phases
"takeoff"/"cruise"/"landing", agreement "full_agreement"/"partial_agreement"/"disagreement".
Decisions: `use_a`, `use_b`, `use_c`, `pilot`, and `confidence N`.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive St | op | deg | fail deriving Repr, DecidableEq, Inhabited
inductive Ph | takeoff | cruise | landing deriving Repr, DecidableEq, Inhabited
inductive Ag | full | part | disagree deriving Repr, DecidableEq, Inhabited

structure Input where
  a : St
  b : St
  c : St
  phase : Ph
  agree : Ag
  altitude : Int
deriving Repr, Inhabited

def St.ofStr : String → Except String St
  | "operational" => pure .op | "degraded" => pure .deg | "failed" => pure .fail
  | s => throw s!"bad status {s}"
def St.str : St → String | .op => "operational" | .deg => "degraded" | .fail => "failed"
def Ph.ofStr : String → Except String Ph
  | "takeoff" => pure .takeoff | "cruise" => pure .cruise | "landing" => pure .landing
  | s => throw s!"bad phase {s}"
def Ph.str : Ph → String | .takeoff => "takeoff" | .cruise => "cruise" | .landing => "landing"
def Ag.ofStr : String → Except String Ag
  | "full_agreement" => pure .full | "partial_agreement" => pure .part | "disagreement" => pure .disagree
  | s => throw s!"bad agreement {s}"
def Ag.str : Ag → String | .full => "full_agreement" | .part => "partial_agreement" | .disagree => "disagreement"

def Input.ofJson (j : Json) : Except String Input := do
  pure { a := ← St.ofStr (← getStr j "comp_a"), b := ← St.ofStr (← getStr j "comp_b"),
         c := ← St.ofStr (← getStr j "comp_c"), phase := ← Ph.ofStr (← getStr j "flight_phase"),
         agree := ← Ag.ofStr (← getStr j "agreement"), altitude := ← getInt j "altitude" }

def Input.toJson (i : Input) : Json := Json.mkObj
  [("comp_a", i.a.str), ("comp_b", i.b.str), ("comp_c", i.c.str), ("flight_phase", i.phase.str),
   ("agreement", i.agree.str), ("altitude", i.altitude)]

/-! Pure helpers (mirror the Python). -/
def base : Ph → Int | .takeoff => 95 | .cruise => 85 | .landing => 98
def factor : Ag → Int | .full => 100 | .part => 85 | .disagree => 60
def conf (i : Input) : Int := (base i.phase * factor i.agree) / 100
def nOp (i : Input) : Nat :=
  (if i.a == .op then 1 else 0) + (if i.b == .op then 1 else 0) + (if i.c == .op then 1 else 0)
def nDeg (i : Input) : Nat :=
  (if i.a == .deg then 1 else 0) + (if i.b == .deg then 1 else 0) + (if i.c == .deg then 1 else 0)
def quorum (i : Input) : Bool := nOp i ≥ 2
def deadZone (i : Input) : Bool :=
  83 ≤ conf i && conf i ≤ 87 && nDeg i == 1 && 9800 ≤ i.altitude && i.altitude ≤ 10200
def badAlt (i : Input) : Bool := i.altitude < 0 || i.altitude > 50000
def invalid (i : Input) : Bool := deadZone i || badAlt i
def critical (i : Input) : Bool := i.phase == .takeoff || i.phase == .landing
def critPilot (i : Input) : Bool := critical i && !(i.agree == .full && quorum i)

def facts (i : Input) : List Fact :=
  when (deadZone i) (fact "dead_zone") ++
  when (badAlt i) (fact "bad_altitude") ++
  when (invalid i) (fact "invalid") ++
  when (i.a != .fail) (fact "alive" ["a"]) ++
  when (i.b != .fail) (fact "alive" ["b"]) ++
  when (i.c != .fail) (fact "alive" ["c"]) ++
  when (quorum i) (fact "quorum") ++
  when (!quorum i) (fact "no_quorum") ++
  when (critPilot i) (fact "critical_needs_pilot") ++
  [fact "conf_is" [toString (conf i)]]

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 'if not valid': invalid state -> pilot, no computers", head := atom "pilot", body := [atom "invalid"] },
  { name := "line 'if not valid': invalid state -> confidence 0", head := atom "confidence" [c "0"], body := [atom "invalid"] },
  { name := "return: confidence from phase x agreement", head := atom "confidence" [v "X"],
    body := [atom "conf_is" [v "X"]], neg := [atom "invalid"] },
  { name := "return: use computer a (alive and quorum)", head := atom "use_a", body := [atom "alive" [c "a"], atom "quorum"], neg := [atom "invalid"] },
  { name := "return: use computer b (alive and quorum)", head := atom "use_b", body := [atom "alive" [c "b"], atom "quorum"], neg := [atom "invalid"] },
  { name := "return: use computer c (alive and quorum)", head := atom "use_c", body := [atom "alive" [c "c"], atom "quorum"], neg := [atom "invalid"] },
  { name := "return: pilot because no quorum", head := atom "pilot", body := [atom "no_quorum"], neg := [atom "invalid"] },
  { name := "_requires_pilot_override: critical phase without full agreement+quorum", head := atom "pilot",
    body := [atom "critical_needs_pilot"], neg := [atom "invalid", atom "no_quorum"] }
]

def templates : Templates := [("invalid", "the state is invalid (dead zone or altitude out of range)"),
  ("dead_zone", "confidence 83-87 with exactly 1 degraded computer at altitude 9800-10200"),
  ("bad_altitude", "altitude is below 0 or above 50000"),
  ("alive", "computer is not failed"), ("quorum", "at least 2 computers are operational"),
  ("no_quorum", "fewer than 2 computers are operational"),
  ("critical_needs_pilot", "takeoff/landing without (full agreement and quorum)"),
  ("conf_is", "computed confidence"),
  ("use_a", "computer A is used"), ("use_b", "computer B is used"), ("use_c", "computer C is used"),
  ("pilot", "pilot intervention is required"), ("confidence", "system confidence is reported")]

def model : SpecModel := { encode, rules, templates, decisions := ["use_a", "use_b", "use_c", "pilot", "confidence"] }

/-- The same function, directly: (use_a, use_b, use_c, pilot, confidence). -/
def direct (i : Input) : Bool × Bool × Bool × Bool × Int :=
  if invalid i then (false, false, false, true, 0)
  else
    let q := quorum i
    let pil := (if critical i then !(i.agree == .full && q) else false)
    (i.a != .fail && q, i.b != .fail && q, i.c != .fail && q, pil || !q, conf i)

/-! ## Q2: Landing can run without pilot intervention. Witness. -/
theorem landing_no_pilot_possible :
    (direct ⟨.op, .op, .op, .landing, .full, 5000⟩).2.2.2.1 = false := by decide

/-- Landing without pilot happens exactly when: valid, full agreement, quorum. -/
theorem landing_no_pilot_iff (i : Input) (h : i.phase = .landing) :
    (direct i).2.2.2.1 = false ↔ (invalid i = false ∧ i.agree = .full ∧ quorum i = true) := by
  unfold direct critical
  cases hv : invalid i <;> cases hq : quorum i <;> cases i.agree <;> simp [h]

/-- Landing without pilot never happens without quorum, nor under partial/no agreement. -/
theorem landing_needs_full_agreement (i : Input) (h : i.phase = .landing)
    (hn : (direct i).2.2.2.1 = false) : i.agree = .full := (landing_no_pilot_iff i h |>.mp hn).2.1

/-! ## Q3: A system with exactly one failed computer can still use computers. -/
theorem one_failed_can_use : (direct ⟨.op, .op, .fail, .cruise, .full, 5000⟩).1 = true := by decide

/-- With computer C failed, computer A or B is used only if both A and B are operational. -/
theorem one_failed_use_requires_both_op (a b : St) (ph : Ph) (ag : Ag) (alt : Int)
    (hu : (direct ⟨a, b, .fail, ph, ag, alt⟩).1 = true ∨ (direct ⟨a, b, .fail, ph, ag, alt⟩).2.1 = true) :
    a = .op ∧ b = .op := by
  cases a <;> cases b <;> unfold direct at hu <;> split at hu <;> simp_all [quorum, nOp]

/-- A failed computer is never used (any position, shown for A). -/
theorem failed_never_used (b c : St) (ph : Ph) (ag : Ag) (alt : Int) :
    (direct ⟨.fail, b, c, ph, ag, alt⟩).1 = false := by
  unfold direct
  split <;> simp
