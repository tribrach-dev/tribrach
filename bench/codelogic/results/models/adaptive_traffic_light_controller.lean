import SpecKit

/-!
# adaptive_traffic_light_controller: `determine_phase_action` as rules

Python (model.py) branch order in `determine_phase_action`:
1. invalid state (dead zone: 1<=t<=3, 4<=q<=6, no emergency; or t<0; or q<0) -> RED/RED, 30, INVALID_ACTION
2. has_emergency -> GREEN/RED, 15, EMERGENCY_OVERRIDE, override_active
3. current_emergency_override -> keep lights, 30, NORMAL_TIMING, override off
4. time_remaining <= 0 -> next light state, base duration, PHASE_TRANSITION
5. extension (>=2 of c1,c2,c3) -> keep lights, t+10, PHASE_EXTENSION
6. otherwise keep lights, t-1, NORMAL_TIMING
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Light where
  | red | yellow | green
deriving Repr, DecidableEq, Inhabited

def Light.name : Light → String
  | .red => "RED" | .yellow => "YELLOW" | .green => "GREEN"

def Light.parse (s : String) : Except String Light :=
  match s with
  | "RED" => pure .red | "YELLOW" => pure .yellow | "GREEN" => pure .green
  | _ => throw s!"bad light {s}"

structure Input where
  ns : Light
  ew : Light
  timeRemaining : Int
  queueSize : Int
  pedCount : Int
  pedWait : Int
  emergency : Bool
  bus : Bool
  overridePrev : Bool
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { ns := ← Light.parse (← getStr j "ns"), ew := ← Light.parse (← getStr j "ew"),
         timeRemaining := ← getInt j "time_remaining", queueSize := ← getInt j "queue_size",
         pedCount := ← getInt j "pedestrian_count", pedWait := ← getInt j "pedestrian_wait_time",
         emergency := ← getBool j "has_emergency", bus := ← getBool j "has_bus",
         overridePrev := ← getBool j "current_emergency_override" }

def Input.toJson (i : Input) : Json := Json.mkObj [("ns", i.ns.name), ("ew", i.ew.name),
  ("time_remaining", i.timeRemaining), ("queue_size", i.queueSize), ("pedestrian_count", i.pedCount),
  ("pedestrian_wait_time", i.pedWait), ("has_emergency", i.emergency), ("has_bus", i.bus),
  ("current_emergency_override", i.overridePrev)]

/-! ## Helpers, as in the Python -/

def baseDuration (q p w : Int) : Int := 30 + min q 10 + min p 5 + min (w / 10) 10

def c1 (i : Input) : Bool := i.bus && decide (i.timeRemaining < 10)
def c2 (i : Input) : Bool := decide (i.queueSize > 5) && decide (i.timeRemaining < 5)
def c3 (i : Input) : Bool := decide (i.pedCount > 2) && decide (i.timeRemaining < 15)
def shouldExtend (i : Input) : Bool :=
  (if c1 i then 1 else 0) + (if c2 i then 1 else 0) + (if c3 i then 1 else 0) ≥ (2 : Nat)

def nextState : Light → Light → Light × Light
  | .green, .red => (.yellow, .red)
  | .yellow, .red => (.red, .red)
  | .red, .red => (.red, .green)
  | .red, .green => (.red, .yellow)
  | .red, .yellow => (.green, .red)
  | _, _ => (.red, .red)

def deadZone (i : Input) : Bool :=
  decide (1 ≤ i.timeRemaining) && decide (i.timeRemaining ≤ 3) && decide (4 ≤ i.queueSize) &&
  decide (i.queueSize ≤ 6) && !i.emergency
def badData (i : Input) : Bool := decide (i.timeRemaining < 0) || decide (i.queueSize < 0)
def invalid (i : Input) : Bool := deadZone i || badData i

/-! ## Facts -/

def facts (i : Input) : List Fact :=
  [fact "cur_ns" [i.ns.name], fact "cur_ew" [i.ew.name],
   fact "next_ns" [(nextState i.ns i.ew).1.name], fact "next_ew" [(nextState i.ns i.ew).2.name],
   fact "dur_base" [toString (baseDuration i.queueSize i.pedCount i.pedWait)],
   fact "dur_ext" [toString (i.timeRemaining + 10)],
   fact "dur_tick" [toString (i.timeRemaining - 1)]] ++
  when (deadZone i) (fact "dead_zone") ++
  when (badData i) (fact "bad_data") ++
  when (invalid i) (fact "invalid") ++
  when i.emergency (fact "emergency") ++
  when i.overridePrev (fact "override_prev") ++
  when (decide (i.timeRemaining ≤ 0)) (fact "expired") ++
  when (c1 i) (fact "c1_bus_short") ++
  when (c2 i) (fact "c2_heavy_short") ++
  when (c3 i) (fact "c3_peds_short") ++
  when (shouldExtend i) (fact "should_extend")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def A (s : String) : Atom := atom "action" [c s]
def decide' (n : String) (action : String) (nsH ewH durH : Atom) (ovr : Bool)
    (body : List Atom) (neg : List Atom) : List Rule :=
  ([A action, nsH, ewH, durH] ++ (if ovr then [atom "override_active"] else [])).map fun h =>
    { name := n, head := h, body := body, neg := neg }

def nsC (s : String) : Atom := atom "ns" [c s]
def ewC (s : String) : Atom := atom "ew" [c s]
def durC (n : Nat) : Atom := atom "duration" [c (toString n)]
def nsV : Atom := atom "ns" [v "X"]
def ewV : Atom := atom "ew" [v "Y"]
def durV : Atom := atom "duration" [v "D"]

def rules : List Rule :=
  decide' "branch 1: invalid state -> RED/RED, 30, INVALID_ACTION" "INVALID_ACTION"
    (nsC "RED") (ewC "RED") (durC 30) false [atom "invalid"] [] ++
  decide' "branch 2: emergency -> NS GREEN/EW RED, 15, EMERGENCY_OVERRIDE" "EMERGENCY_OVERRIDE"
    (nsC "GREEN") (ewC "RED") (durC 15) true [atom "emergency"] [atom "invalid"] ++
  decide' "branch 3: clear previous override, keep lights, 30" "NORMAL_TIMING"
    nsV ewV (durC 30) false [atom "override_prev", atom "cur_ns" [v "X"], atom "cur_ew" [v "Y"]]
    [atom "invalid", atom "emergency"] ++
  decide' "branch 4: time expired -> next phase, base duration" "PHASE_TRANSITION"
    nsV ewV durV false [atom "expired", atom "next_ns" [v "X"], atom "next_ew" [v "Y"], atom "dur_base" [v "D"]]
    [atom "invalid", atom "emergency", atom "override_prev"] ++
  decide' "branch 5: extend phase (>=2 of 3 conditions), t+10" "PHASE_EXTENSION"
    nsV ewV durV false [atom "should_extend", atom "cur_ns" [v "X"], atom "cur_ew" [v "Y"], atom "dur_ext" [v "D"]]
    [atom "invalid", atom "emergency", atom "override_prev", atom "expired"] ++
  decide' "branch 6: normal countdown, t-1" "NORMAL_TIMING"
    nsV ewV durV false [atom "cur_ns" [v "X"], atom "cur_ew" [v "Y"], atom "dur_tick" [v "D"]]
    [atom "invalid", atom "emergency", atom "override_prev", atom "expired", atom "should_extend"]

def templates : Templates := [
  ("dead_zone", "dead zone: 1<=time<=3, 4<=queue<=6, no emergency"),
  ("bad_data", "time_remaining or queue_size is negative"),
  ("invalid", "the state is invalid (dead zone or negative data)"),
  ("emergency", "an emergency vehicle is present"),
  ("override_prev", "an emergency override was already active"),
  ("expired", "time_remaining <= 0"),
  ("c1_bus_short", "bus present and time_remaining < 10"),
  ("c2_heavy_short", "queue > 5 and time_remaining < 5"),
  ("c3_peds_short", "pedestrians > 2 and time_remaining < 15"),
  ("should_extend", "at least 2 of the 3 extension conditions hold"),
  ("cur_ns", "NS light is currently $1"), ("cur_ew", "EW light is currently $1"),
  ("next_ns", "next NS light in sequence is $1"), ("next_ew", "next EW light in sequence is $1"),
  ("dur_base", "base duration would be $1"), ("dur_ext", "extended duration would be $1"),
  ("dur_tick", "countdown duration would be $1"),
  ("action", "action type is $1"), ("ns", "new NS light is $1"), ("ew", "new EW light is $1"),
  ("duration", "phase duration is $1"), ("override_active", "override_active is true")]

def model : SpecModel := { encode := encode, rules := rules, templates := templates, decisions := ["action", "ns", "ew", "duration", "override_active"] }

/-! ## The function written directly -/

structure Out where
  ns : Light
  ew : Light
  dur : Int
  action : String
  ovr : Bool
deriving Repr, DecidableEq

def direct (i : Input) : Out :=
  if invalid i then ⟨.red, .red, 30, "INVALID_ACTION", false⟩
  else if i.emergency then ⟨.green, .red, 15, "EMERGENCY_OVERRIDE", true⟩
  else if i.overridePrev then ⟨i.ns, i.ew, 30, "NORMAL_TIMING", false⟩
  else if i.timeRemaining ≤ 0 then
    ⟨(nextState i.ns i.ew).1, (nextState i.ns i.ew).2, baseDuration i.queueSize i.pedCount i.pedWait,
      "PHASE_TRANSITION", false⟩
  else if shouldExtend i then ⟨i.ns, i.ew, i.timeRemaining + 10, "PHASE_EXTENSION", false⟩
  else ⟨i.ns, i.ew, i.timeRemaining - 1, "NORMAL_TIMING", false⟩

/-! ## Theorems -/

/-- Emergency override fires only for a valid state with an emergency, whatever the lights. -/
theorem override_iff (i : Input) :
    (direct i).action = "EMERGENCY_OVERRIDE" ↔ (i.emergency = true ∧ i.timeRemaining ≥ 0 ∧ i.queueSize ≥ 0) := by
  unfold direct invalid deadZone badData
  cases he : i.emergency <;> repeat' split
  all_goals simp_all
  all_goals omega

/-- Whenever the action is EMERGENCY_OVERRIDE, the output is NS GREEN, EW RED, 15 (and override on). -/
theorem override_output (i : Input) : (direct i).action = "EMERGENCY_OVERRIDE" →
    (direct i).ns = .green ∧ (direct i).ew = .red ∧ (direct i).dur = 15 ∧ (direct i).ovr = true := by
  unfold direct
  repeat' split
  all_goals simp_all

/-- Output G/R/15 with override on implies it came from the emergency branch only. -/
theorem output_is_override_only (i : Input) :
    (direct i).ovr = true → (direct i).action = "EMERGENCY_OVERRIDE" := by
  unfold direct
  repeat' split
  all_goals simp_all

/-- Counterexample to the stronger reading "has_emergency ⇒ G/R/15": negative time. -/
theorem emergency_not_always_override :
    ∃ i : Input, i.emergency = true ∧ (direct i).action ≠ "EMERGENCY_OVERRIDE" :=
  ⟨{ ns := .red, ew := .red, timeRemaining := -1, queueSize := 0, pedCount := 0, pedWait := 0,
     emergency := true, bus := false, overridePrev := false }, by decide⟩

/-- With a valid state (time>=0, queue>=0), has_emergency always gives G/R/15, for any lights
and any previous override flag. -/
theorem emergency_valid_always (i : Input) (ht : i.timeRemaining ≥ 0) (hq : i.queueSize ≥ 0)
    (he : i.emergency = true) :
    direct i = ⟨.green, .red, 15, "EMERGENCY_OVERRIDE", true⟩ := by
  unfold direct invalid deadZone badData
  simp_all

/-- Red-Red can trigger the override. -/
theorem red_red_override :
    direct { ns := .red, ew := .red, timeRemaining := 20, queueSize := 0, pedCount := 0, pedWait := 0,
             emergency := true, bus := false, overridePrev := false }
      = ⟨.green, .red, 15, "EMERGENCY_OVERRIDE", true⟩ := by decide
