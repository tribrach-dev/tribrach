import SpecKit

/-!
# autonomous_highway_merge_control: determine_merge_decision

Decisions: the command (`execute_merge`, `abort_merge`, `emergency_brake`,
`adjust_speed`) and `safe_to_merge`.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive VT | auto | human | ev deriving Repr, DecidableEq, Inhabited
inductive Wx | clear | rainy | adverse deriving Repr, DecidableEq, Inhabited

structure Input where
  vt : VT
  wx : Wx
  gap : Int
  rate : Int
  matched : Bool
  emerg : Bool
deriving Repr, Inhabited

def VT.ofString : String → Except String VT
  | "autonomous" => .ok .auto | "human_driven" => .ok .human | "emergency_vehicle" => .ok .ev
  | s => .error s!"bad v_type {s}"
def VT.toStr : VT → String | .auto => "autonomous" | .human => "human_driven" | .ev => "emergency_vehicle"
def Wx.ofString : String → Except String Wx
  | "clear" => .ok .clear | "rainy" => .ok .rainy | "adverse" => .ok .adverse
  | s => .error s!"bad weather {s}"
def Wx.toStr : Wx → String | .clear => "clear" | .rainy => "rainy" | .adverse => "adverse"

def Input.ofJson (j : Json) : Except String Input := do
  pure { vt := ← VT.ofString (← getStr j "v_type"), wx := ← Wx.ofString (← getStr j "weather"),
         gap := ← getInt j "gap_size", rate := ← getInt j "closing_rate",
         matched := ← getBool j "speed_matched", emerg := ← getBool j "emergency_present" }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("v_type", i.vt.toStr), ("weather", i.wx.toStr), ("gap_size", i.gap),
    ("closing_rate", i.rate), ("speed_matched", i.matched), ("emergency_present", i.emerg)]

def base : VT → Int | .auto => 30 | .human => 45 | .ev => 25
def mult : Wx → Int | .clear => 10 | .rainy => 13 | .adverse => 17
def thr (i : Input) : Int := (base i.vt * mult i.wx) / 10

def deadZone (i : Input) : Bool := (48 ≤ i.gap && i.gap ≤ 52) && (18 ≤ i.rate && i.rate ≤ 22)
def quorum (i : Input) : Bool :=
  ((if i.gap ≥ thr i then 1 else 0) + (if i.rate < 15 then 1 else 0) + (if i.matched then 1 else 0) : Nat) ≥ 2

def facts (i : Input) : List Fact :=
  when (deadZone i) (fact "dead_zone") ++
  when (i.rate > 30) (fact "critical") ++
  when (i.emerg && i.vt != .ev) (fact "emergency_override") ++
  when (quorum i) (fact "quorum") ++
  when (i.gap ≥ thr i + 10) (fact "wide_gap")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "dead zone: adjust speed", head := atom "adjust_speed", body := [atom "dead_zone"] },
  { name := "critical closing rate: emergency brake", head := atom "emergency_brake", body := [atom "critical"],
    neg := [atom "dead_zone"] },
  { name := "emergency present, not an emergency vehicle: abort", head := atom "abort_merge",
    body := [atom "emergency_override"], neg := [atom "dead_zone", atom "critical"] },
  { name := "quorum and wide gap: execute", head := atom "execute_merge", body := [atom "quorum", atom "wide_gap"],
    neg := [atom "dead_zone", atom "critical", atom "emergency_override"] },
  { name := "quorum and wide gap: execute", head := atom "safe_to_merge", body := [atom "quorum", atom "wide_gap"],
    neg := [atom "dead_zone", atom "critical", atom "emergency_override"] },
  { name := "quorum but gap under threshold+10: adjust speed", head := atom "adjust_speed", body := [atom "quorum"],
    neg := [atom "dead_zone", atom "critical", atom "emergency_override", atom "wide_gap"] },
  { name := "quorum not met: abort", head := atom "abort_merge", body := [],
    neg := [atom "dead_zone", atom "critical", atom "emergency_override", atom "quorum"] }
]

def templates : Templates := [("dead_zone", "gap is 48-52 m and closing rate 18-22 m/s"),
  ("critical", "closing rate is over 30 m/s"), ("emergency_override", "an emergency vehicle is present and this vehicle is not one"),
  ("quorum", "at least 2 of: gap >= threshold, closing rate < 15, speed matched"),
  ("wide_gap", "gap is at least threshold + 10"),
  ("execute_merge", "merge is executed"), ("abort_merge", "merge is aborted"),
  ("emergency_brake", "emergency brake"), ("adjust_speed", "speed is adjusted"),
  ("safe_to_merge", "safe_to_merge is true")]

def model : SpecModel := { encode := encode, rules := rules, templates := templates, decisions := ["execute_merge", "abort_merge", "emergency_brake", "adjust_speed", "safe_to_merge"] }

inductive Cmd | exec | abort | brake | adjust deriving Repr, DecidableEq

/-- The same function, written directly, to check the rules against. -/
def direct (i : Input) : Cmd × Bool :=
  if deadZone i then (.adjust, false)
  else if i.rate > 30 then (.brake, false)
  else if i.emerg && i.vt != .ev then (.abort, false)
  else if quorum i then (if i.gap ≥ thr i + 10 then (.exec, true) else (.adjust, false))
  else (.abort, false)

/-- Safety: non-emergency vehicles with an emergency present never execute a merge. -/
theorem no_exec_with_emergency (i : Input) (h1 : i.emerg = true) (h2 : i.vt ≠ .ev) :
    (direct i).1 ≠ .exec := by
  unfold direct
  have : (i.emerg && i.vt != VT.ev) = true := by simp [h1, h2]
  split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all

/-- Safe flag is true exactly when the command is execute. -/
theorem safe_iff_exec (i : Input) : (direct i).2 = true ↔ (direct i).1 = .exec := by
  unfold direct
  repeat' split
  all_goals simp_all

/-- Brake happens exactly when closing_rate > 30 (the dead zone never overlaps it). -/
theorem brake_iff (i : Input) : (direct i).1 = .brake ↔ i.rate > 30 := by
  unfold direct deadZone
  repeat' split
  all_goals simp_all
  all_goals omega

/-- Emergency vehicle, gap 45, closing rate 25: never brakes, whatever the weather or flags.
    (25 is not over 30, and gap 45 is outside the dead zone.) -/
theorem ev_gap45_rate25_no_brake (i : Input) (h1 : i.vt = .ev) (h2 : i.gap = 45) (h3 : i.rate = 25) :
    (direct i).1 ≠ .brake := by
  rw [Ne, brake_iff]; omega

/-- ... and it is never aborted for the emergency flag either: it merges only if quorum and gap ≥ thr+10. -/
theorem ev_gap45_rate25_outcome (i : Input) (h1 : i.vt = .ev) (h2 : i.gap = 45) (h3 : i.rate = 25) :
    direct i = (if quorum i then (if i.gap ≥ thr i + 10 then (.exec, true) else (.adjust, false)) else (.abort, false)) := by
  unfold direct deadZone
  simp [h1, h2, h3]
