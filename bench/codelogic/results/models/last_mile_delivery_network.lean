import SpecKit

/-!
# determine_vehicle_assignment (last-mile delivery network), as rules

Python line references are to `../model.py` function `determine_vehicle_assignment`:

    1. dead zone (truck 20..25, drone 25..35, robot 15..20)  -> Waitlist
    2. emergency and battery > 15                            -> Assigned
    3. score = #{weather, battery, capacity, distance, priority, not_overloaded}
         score >= 4 -> Assigned ; score == 3 -> Waitlist ; else Rejected

Battery, loads and distances are modelled as integers. Every threshold in the
code is an integer, and each open interval between two thresholds contains an
integer, so a real-valued input always behaves like some integer input.
(`capacity * 80 // 100` is floor division, which Lean's `Int` `/` matches for
a positive divisor.)
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Vehicle | truck | drone | robot deriving Repr, DecidableEq, Inhabited
inductive Priority | standard | urgent | emergency deriving Repr, DecidableEq, Inhabited
inductive Weather | clear | rain | storm deriving Repr, DecidableEq, Inhabited

def Vehicle.name : Vehicle → String | .truck => "Truck" | .drone => "Drone" | .robot => "Robot"
def Priority.name : Priority → String | .standard => "Standard" | .urgent => "Urgent" | .emergency => "Emergency"
def Weather.name : Weather → String | .clear => "Clear" | .rain => "Rain" | .storm => "Storm"

def Vehicle.parse : String → Except String Vehicle
  | "Truck" => pure .truck | "Drone" => pure .drone | "Robot" => pure .robot
  | s => throw s!"unknown vehicle {s}"
def Priority.parse : String → Except String Priority
  | "Standard" => pure .standard | "Urgent" => pure .urgent | "Emergency" => pure .emergency
  | s => throw s!"unknown priority {s}"
def Weather.parse : String → Except String Weather
  | "Clear" => pure .clear | "Rain" => pure .rain | "Storm" => pure .storm
  | s => throw s!"unknown weather {s}"

structure Input where
  vehicle : Vehicle
  battery : Int
  load : Int
  capacity : Int
  weight : Int
  distance : Int
  priority : Priority
  weather : Weather
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { vehicle := ← Vehicle.parse (← getStr j "vehicle"), battery := ← getInt j "battery",
         load := ← getInt j "load", capacity := ← getInt j "capacity", weight := ← getInt j "weight",
         distance := ← getInt j "distance", priority := ← Priority.parse (← getStr j "priority"),
         weather := ← Weather.parse (← getStr j "weather") }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("vehicle", i.vehicle.name), ("battery", i.battery), ("load", i.load), ("capacity", i.capacity),
    ("weight", i.weight), ("distance", i.distance), ("priority", i.priority.name), ("weather", i.weather.name)]

/-! The conditions, written once and used by both `facts` and `direct`. -/

def deadZone (i : Input) : Bool :=
  match i.vehicle with
  | .truck => 20 ≤ i.battery && i.battery ≤ 25
  | .drone => 25 ≤ i.battery && i.battery ≤ 35
  | .robot => 15 ≤ i.battery && i.battery ≤ 20

def emergencyOverride (i : Input) : Bool := i.priority == .emergency && i.battery > 15

def weatherOk (i : Input) : Bool :=
  match i.vehicle with
  | .truck => true
  | _ => i.weather != .storm

def batteryOk (i : Input) : Bool :=
  match i.vehicle with
  | .truck => i.battery ≥ 25
  | .drone => i.battery ≥ 35
  | .robot => i.battery ≥ 20

def capacityOk (i : Input) : Bool := i.load + i.weight ≤ i.capacity

def distanceOk (i : Input) : Bool :=
  match i.vehicle with
  | .truck => i.distance ≤ 200
  | .drone => i.distance ≤ 30
  | .robot => i.distance ≤ 50

def priorityOk (i : Input) : Bool :=
  match i.priority with
  | .emergency => true
  | .urgent => i.battery ≥ 40
  | .standard => true

def notOverloaded (i : Input) : Bool := i.load < i.capacity * 80 / 100

def score (i : Input) : Nat :=
  (if weatherOk i then 1 else 0) + (if batteryOk i then 1 else 0) + (if capacityOk i then 1 else 0) +
  (if distanceOk i then 1 else 0) + (if priorityOk i then 1 else 0) + (if notOverloaded i then 1 else 0)

def facts (i : Input) : List Fact :=
  [fact "vehicle" [i.vehicle.name], fact "priority" [i.priority.name], fact "weather" [i.weather.name]] ++
  when (deadZone i) (fact "dead_zone") ++
  when (emergencyOverride i) (fact "emergency_override") ++
  when (weatherOk i) (fact "weather_ok") ++
  when (batteryOk i) (fact "battery_ok") ++
  when (capacityOk i) (fact "capacity_ok") ++
  when (distanceOk i) (fact "distance_ok") ++
  when (priorityOk i) (fact "priority_ok") ++
  when (notOverloaded i) (fact "not_overloaded") ++
  when (score i ≥ 4) (fact "quorum") ++
  when (score i = 3) (fact "borderline") ++
  when (score i ≤ 2) (fact "too_few")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 1: battery dead zone waits", head := atom "waitlist", body := [atom "dead_zone"] },
  { name := "line 2: emergency override assigns", head := atom "assigned", body := [atom "emergency_override"],
    neg := [atom "dead_zone"] },
  { name := "line 3: quorum of 4 conditions assigns", head := atom "assigned", body := [atom "quorum"],
    neg := [atom "dead_zone", atom "emergency_override"] },
  { name := "line 3: exactly 3 conditions waits", head := atom "waitlist", body := [atom "borderline"],
    neg := [atom "dead_zone", atom "emergency_override"] },
  { name := "line 3: under 3 conditions rejects", head := atom "rejected", body := [atom "too_few"],
    neg := [atom "dead_zone", atom "emergency_override"] }
]

def templates : Templates := [("dead_zone", "the battery is in the vehicle's dead zone"),
  ("emergency_override", "the package is an emergency and battery is over 15"),
  ("weather_ok", "the weather is compatible with the vehicle"), ("battery_ok", "battery meets the vehicle's minimum"),
  ("capacity_ok", "the package fits the capacity"), ("distance_ok", "the distance is within the vehicle's range"),
  ("priority_ok", "the priority is acceptable (urgent needs battery 40+)"),
  ("not_overloaded", "current load is under 80% of capacity"),
  ("quorum", "at least 4 of the 6 conditions hold"), ("borderline", "exactly 3 of the 6 conditions hold"),
  ("too_few", "at most 2 of the 6 conditions hold"),
  ("vehicle", "the vehicle is a $1"), ("priority", "the priority is $1"), ("weather", "the weather is $1"),
  ("assigned", "the package is assigned"), ("waitlist", "the package is waitlisted"),
  ("rejected", "the package is rejected")]

def model : SpecModel := { encode, rules, templates, decisions := ["assigned", "waitlist", "rejected"] }

inductive Decision | assigned | waitlist | rejected deriving Repr, DecidableEq

/-- The same function, written directly, to check the rules against. -/
def direct (i : Input) : Decision :=
  if deadZone i then .waitlist
  else if emergencyOverride i then .assigned
  else if score i ≥ 4 then .assigned
  else if score i ≥ 3 then .waitlist
  else .rejected

/-! ## Q3: a vehicle in its battery dead zone is never assigned. -/

theorem dead_zone_never_assigned (i : Input) (h : deadZone i = true) : direct i ≠ .assigned := by
  unfold direct; simp [h]

theorem dead_zone_always_waitlisted (i : Input) (h : deadZone i = true) : direct i = .waitlist := by
  unfold direct; simp [h]

/-- Even an emergency package is only waitlisted in the dead zone. -/
theorem dead_zone_beats_emergency (i : Input) (h : deadZone i = true) (e : i.priority = .emergency) :
    direct i = .waitlist := dead_zone_always_waitlisted i h

/-! ## Q2: drones in a storm. -/

/-- For every input: assigned exactly when outside the dead zone and either the emergency override
fires or at least 4 of the 6 conditions hold. -/
theorem assigned_iff (i : Input) :
    direct i = .assigned ↔ (deadZone i = false ∧ (emergencyOverride i = true ∨ score i ≥ 4)) := by
  unfold direct
  by_cases hd : deadZone i = true
  · simp [hd]
  · have hd' : deadZone i = false := by simpa using hd
    simp only [hd', hd, if_false, Bool.false_eq_true, true_and]
    by_cases he : emergencyOverride i = true
    · simp [he]
    · by_cases h4 : score i ≥ 4
      · simp [he, h4]
      · by_cases h3 : score i ≥ 3 <;> simp [he, h4, h3]

/-- In a storm a drone is assigned exactly when outside the dead zone and either the emergency override
fires, or at least 4 of the 5 non-weather conditions hold (weather always fails). -/
theorem drone_storm_assigned_iff (i : Input) (_hv : i.vehicle = .drone) (_hw : i.weather = .storm) :
    direct i = .assigned ↔
      (deadZone i = false ∧ (emergencyOverride i = true ∨ score i ≥ 4)) := assigned_iff i

theorem drone_storm_weather_fails (i : Input) (hv : i.vehicle = .drone) (hw : i.weather = .storm) :
    weatherOk i = false := by
  simp [weatherOk, hv, hw]

/-- Drones in a storm can be assigned: witness. -/
theorem drone_storm_can_be_assigned :
    ∃ i : Input, i.vehicle = .drone ∧ i.weather = .storm ∧ direct i = .assigned :=
  ⟨⟨.drone, 50, 0, 100, 5, 10, .standard, .storm⟩, rfl, rfl, by decide⟩

/-- Via the emergency override, storm and everything else is ignored: any drone emergency with battery
16..24 or over 35 is assigned. -/
theorem drone_storm_emergency_assigned (i : Input) (hv : i.vehicle = .drone) (hw : i.weather = .storm)
    (hp : i.priority = .emergency) (hb : i.battery > 15) (hd : i.battery < 25 ∨ i.battery > 35) :
    direct i = .assigned := by
  have : deadZone i = false := by
    rcases hd with h | h <;> simp [deadZone, hv] <;> omega
  unfold direct
  simp [this, emergencyOverride, hp, hb]

/-- Without the emergency override, a storm drone needs 4 of the 5 remaining conditions, so it can never
be assigned when it is Urgent with a battery under 25 (battery and priority both fail too). -/
theorem drone_storm_urgent_low_battery_not_assigned (i : Input) (hv : i.vehicle = .drone)
    (hw : i.weather = .storm) (hp : i.priority = .urgent) (hb : i.battery < 25) :
    direct i ≠ .assigned := by
  have h1 : weatherOk i = false := by simp [weatherOk, hv, hw]
  have h2 : batteryOk i = false := by simp [batteryOk, hv]; omega
  have h3 : priorityOk i = false := by simp [priorityOk, hp]; omega
  have hs : score i ≤ 3 := by
    unfold score; rw [h1, h2, h3]
    by_cases a : capacityOk i = true <;> by_cases b : distanceOk i = true <;>
      by_cases c : notOverloaded i = true <;> simp [a, b, c]
  have h4 : emergencyOverride i = false := by simp [emergencyOverride, hp]
  have hn : ¬ (4 ≤ score i) := by omega
  unfold direct
  by_cases hd : deadZone i = true <;> simp [hd, h4, hn] <;> split <;> simp
