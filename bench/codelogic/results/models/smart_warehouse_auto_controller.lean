import SpecKit

/-!
# smart_warehouse_auto_controller: `determine_task_assignment` as rules

Models `model.py`'s `determine_task_assignment`. Line numbers in rule names
refer to `model.py`. Decisions: `approved` / `rejected`, `requires_supervision`,
and `boost N` (priority_boost). `estimated_duration` is not a rule decision
(it depends on efficiency, not on any branch); it is in `direct` and is
checked against the Python by `check_py.py`.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Robot | picking | transport | sorting | inspection
  deriving DecidableEq, Repr, Inhabited
inductive Item | fragile | heavy | standard | hazardous | frozen | perishable
  deriving DecidableEq, Repr, Inhabited
inductive Prio | critical | high | normal | low
  deriving DecidableEq, Repr, Inhabited
inductive Zone | safe | caution | hazard | emergency
  deriving DecidableEq, Repr, Inhabited

def Robot.parse : String → Except String Robot
  | "PickingRobot" => .ok .picking | "TransportRobot" => .ok .transport
  | "SortingRobot" => .ok .sorting | "InspectionRobot" => .ok .inspection
  | s => .error s!"unknown robot_type {s}"
def Item.parse : String → Except String Item
  | "Fragile" => .ok .fragile | "Heavy" => .ok .heavy | "Standard" => .ok .standard
  | "Hazardous" => .ok .hazardous | "Frozen" => .ok .frozen | "Perishable" => .ok .perishable
  | s => .error s!"unknown item_type {s}"
def Prio.parse : String → Except String Prio
  | "Critical" => .ok .critical | "High" => .ok .high | "Normal" => .ok .normal | "Low" => .ok .low
  | s => .error s!"unknown priority {s}"
def Zone.parse : String → Except String Zone
  | "Safe" => .ok .safe | "Caution" => .ok .caution | "Hazard" => .ok .hazard | "Emergency" => .ok .emergency
  | s => .error s!"unknown zone_safety {s}"

def Robot.name : Robot → String
  | .picking => "PickingRobot" | .transport => "TransportRobot" | .sorting => "SortingRobot" | .inspection => "InspectionRobot"
def Item.name : Item → String
  | .fragile => "Fragile" | .heavy => "Heavy" | .standard => "Standard"
  | .hazardous => "Hazardous" | .frozen => "Frozen" | .perishable => "Perishable"
def Prio.name : Prio → String
  | .critical => "Critical" | .high => "High" | .normal => "Normal" | .low => "Low"
def Zone.name : Zone → String
  | .safe => "Safe" | .caution => "Caution" | .hazard => "Hazard" | .emergency => "Emergency"

structure Input where
  robot : Robot
  item : Item
  priority : Prio
  battery : Int
  efficiency : Int
  zone : Zone
  humans : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { robot := ← Robot.parse (← getStr j "robot_type"),
         item := ← Item.parse (← getStr j "item_type"),
         priority := ← Prio.parse (← getStr j "priority"),
         battery := ← getInt j "battery_level",
         efficiency := ← getInt j "efficiency",
         zone := ← Zone.parse (← getStr j "zone_safety"),
         humans := ← getInt j "humans_in_zone" }

def Input.toJson (i : Input) : Json := Json.mkObj
  [("robot_type", i.robot.name), ("item_type", i.item.name), ("priority", i.priority.name),
   ("battery_level", i.battery), ("efficiency", i.efficiency), ("zone_safety", i.zone.name),
   ("humans_in_zone", i.humans)]

/-! ## The helper functions of model.py -/

def handles : Robot → Item → Bool
  | .picking, it => it == .standard || it == .fragile
  | .transport, it => it == .standard || it == .heavy || it == .hazardous
  | .sorting, it => it == .standard || it == .fragile || it == .heavy
  | .inspection, _ => true

def baseDur : Item → Int
  | .fragile => 30 | .heavy => 50 | .hazardous => 40 | .frozen => 20 | .perishable => 20 | .standard => 10

def prioVal : Prio → Int
  | .critical => 100 | .high => 75 | .normal => 50 | .low => 25

def zoneAllows (z : Zone) : Bool := !(z == .emergency || z == .hazard)

def minBattery : Item → Int
  | .heavy => 40 | .hazardous => 50 | _ => 20

def batteryOk (b : Int) (it : Item) : Bool := decide (b ≥ minBattery it)

/-- Python `duration + (duration * factor // 10)` with `factor = (100 - eff) // 10`
(divisors are positive, so floor division = Lean's `/`). -/
def effDur (d eff : Int) : Int := d + (d * ((100 - eff) / 10) / 10)

def hazHeavy (it : Item) : Bool := it == .hazardous || it == .heavy

def criticalOverride (i : Input) : Bool :=
  i.priority == .critical && handles i.robot i.item && decide (i.battery ≥ 15)

/-! ## Facts: every condition the code tests -/

def facts (i : Input) : List Fact :=
  when (i.priority == .critical) (fact "prio_critical") ++
  when (i.priority == .high) (fact "prio_high") ++
  when (i.priority == .normal) (fact "prio_normal") ++
  when (i.priority == .low) (fact "prio_low") ++
  when (handles i.robot i.item) (fact "capable") ++
  when (decide (i.battery ≥ 15)) (fact "battery_emergency_min") ++
  when (criticalOverride i) (fact "critical_override") ++
  when (zoneAllows i.zone) (fact "zone_ok") ++
  when (batteryOk i.battery i.item) (fact "battery_ok") ++
  when (hazHeavy i.item) (fact "hazardous_or_heavy") ++
  when (decide (i.humans = 0)) (fact "no_humans") ++
  when (i.item == .hazardous) (fact "item_hazardous") ++
  when (i.item == .heavy) (fact "item_heavy") ++
  when (i.robot == .transport) (fact "robot_transport")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  -- critical override (lines 148-159)
  { name := "line 150: critical override approves", head := atom "approved", body := [atom "critical_override"] },
  { name := "line 157: critical override on hazardous/heavy needs supervision",
    head := atom "requires_supervision", body := [atom "critical_override", atom "hazardous_or_heavy"] },
  { name := "line 158: critical override boost 100", head := atom "boost" [c "100"], body := [atom "critical_override"] },
  -- rejections (lines 164, 174, 184)
  { name := "line 164: robot cannot handle item", head := atom "rejected", body := [],
    neg := [atom "critical_override", atom "capable"] },
  { name := "line 174: zone is Hazard/Emergency", head := atom "rejected", body := [atom "capable"],
    neg := [atom "critical_override", atom "zone_ok"] },
  { name := "line 184: battery below the item minimum", head := atom "rejected", body := [atom "capable", atom "zone_ok"],
    neg := [atom "critical_override", atom "battery_ok"] },
  -- normal approval (line 192 onwards)
  { name := "line 204: all checks passed, approved", head := atom "approved",
    body := [atom "capable", atom "zone_ok", atom "battery_ok"], neg := [atom "critical_override"] },
  { name := "line 197: hazardous/heavy with no humans needs supervision", head := atom "requires_supervision",
    body := [atom "capable", atom "zone_ok", atom "battery_ok", atom "hazardous_or_heavy", atom "no_humans"],
    neg := [atom "critical_override"] },
  { name := "line 202: boost 100 (Critical priority)", head := atom "boost" [c "100"],
    body := [atom "capable", atom "zone_ok", atom "battery_ok", atom "prio_critical"], neg := [atom "critical_override"] },
  { name := "line 202: boost 75 (High priority)", head := atom "boost" [c "75"],
    body := [atom "capable", atom "zone_ok", atom "battery_ok", atom "prio_high"], neg := [atom "critical_override"] },
  { name := "line 202: boost 50 (Normal priority)", head := atom "boost" [c "50"],
    body := [atom "capable", atom "zone_ok", atom "battery_ok", atom "prio_normal"], neg := [atom "critical_override"] },
  { name := "line 202: boost 25 (Low priority)", head := atom "boost" [c "25"],
    body := [atom "capable", atom "zone_ok", atom "battery_ok", atom "prio_low"], neg := [atom "critical_override"] }
]

def templates : Templates := [
  ("prio_critical", "priority is Critical"), ("prio_high", "priority is High"),
  ("prio_normal", "priority is Normal"), ("prio_low", "priority is Low"),
  ("capable", "the robot type can handle the item type"),
  ("battery_emergency_min", "battery is at least 15"),
  ("critical_override", "the critical override applies (Critical, capable, battery >= 15)"),
  ("zone_ok", "the zone is Safe or Caution"),
  ("battery_ok", "battery meets the item minimum (Heavy 40, Hazardous 50, others 20)"),
  ("hazardous_or_heavy", "the item is Hazardous or Heavy"),
  ("no_humans", "no humans are in the zone"),
  ("item_hazardous", "the item is Hazardous"), ("item_heavy", "the item is Heavy"),
  ("robot_transport", "the robot is a TransportRobot"),
  ("approved", "the task is approved"), ("rejected", "the task is rejected"),
  ("requires_supervision", "supervision is required"), ("boost", "priority_boost is $1")]

def model : SpecModel := { encode, rules, templates, decisions := ["approved", "rejected", "requires_supervision", "boost"] }

/-! ## The same function, written directly (mirrors model.py) -/

structure Out where
  approved : Bool
  duration : Int
  supervision : Bool
  boost : Int
deriving DecidableEq, Repr

def direct (i : Input) : Out :=
  if criticalOverride i then
    ⟨true, effDur (baseDur i.item) i.efficiency, hazHeavy i.item, 100⟩
  else if !handles i.robot i.item then ⟨false, 0, false, 0⟩
  else if !zoneAllows i.zone then ⟨false, 0, false, 0⟩
  else if !batteryOk i.battery i.item then ⟨false, 0, false, 0⟩
  else ⟨true, effDur (baseDur i.item) i.efficiency, hazHeavy i.item && decide (i.humans = 0), prioVal i.priority⟩

/-! ## Theorems -/

theorem minBattery_ge (it : Item) : 20 ≤ minBattery it := by cases it <;> simp [minBattery]

/-- Q2: approval below battery 20 happens only through the critical override:
Critical priority, capable robot, battery in [15, 19]. -/
theorem low_battery_approval (i : Input) (h : (direct i).approved = true) (hb : i.battery < 20) :
    i.priority = .critical ∧ handles i.robot i.item = true ∧ 15 ≤ i.battery := by
  have key := minBattery_ge i.item
  unfold direct at h
  split at h
  · rename_i hc
    unfold criticalOverride at hc
    simp at hc
    exact ⟨hc.1.1, hc.1.2, hc.2⟩
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i _ _ hbat
          simp [batteryOk] at hbat
          omega

/-- Converse: the override really approves in [15, 19]. -/
theorem low_battery_override (i : Input) (h1 : i.priority = .critical) (h2 : handles i.robot i.item = true)
    (h3 : 15 ≤ i.battery) : (direct i).approved = true := by
  unfold direct criticalOverride
  simp [h1, h2, h3]

/-- Q3, part 1: on the normal path (no critical override), an approved Heavy
task with humans present does not require supervision (true of any robot, approved or not). -/
theorem heavy_transport_normal_path (i : Input) (hi : i.item = .heavy)
    (hh : 0 < i.humans) (hn : criticalOverride i = false) :
    (direct i).supervision = false := by
  unfold direct
  simp only [hn]
  simp only [Bool.false_eq_true, ite_false]
  split
  · simp_all
  · split
    · simp_all
    · split
      · simp_all
      · simp [hi, hazHeavy]; omega

/-- Q3, part 2: but the critical override requires supervision for every Heavy
item whatever the humans count, so "approved with humans present implies no
supervision" is false. -/
theorem heavy_transport_critical (i : Input) (hr : i.robot = .transport) (hi : i.item = .heavy)
    (hp : i.priority = .critical) (hb : 15 ≤ i.battery) :
    (direct i).approved = true ∧ (direct i).supervision = true := by
  unfold direct criticalOverride
  simp [hp, hb, hr, hi, handles, hazHeavy]
