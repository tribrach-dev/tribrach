import SpecKit

/-!
# autonomous_tractor_fleet_coordination: determine_task_assignment

Model of `../model.py`. Fuel, maintenance hours and distance are floats in the
Python; every threshold is an integer with `<`/`<=`, so integer inputs reach
every region (a float such as 22.5 behaves like 23, 49.5 like 49 for `< 50`, etc.).
Task and weather are strings: "planting"/"harvesting"/"spraying"/"tillage",
"sunny"/"rainy"/"stormy".
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  task : String
  weather : String
  fuel : Int
  maint : Int
  equip : Bool
  deadline : Bool
  dist : Int
  collision : Bool
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { task := ← getStr j "task", weather := ← getStr j "weather", fuel := ← getInt j "fuel",
         maint := ← getInt j "maint", equip := ← getBool j "equip", deadline := ← getBool j "deadline",
         dist := ← getInt j "dist", collision := ← getBool j "collision" }

def Input.toJson (i : Input) : Json := Json.mkObj
  [("task", i.task), ("weather", i.weather), ("fuel", i.fuel), ("maint", i.maint),
   ("equip", i.equip), ("deadline", i.deadline), ("dist", i.dist), ("collision", i.collision)]

def critical (i : Input) : Bool := 18 ≤ i.fuel && i.fuel ≤ 22 && 195 ≤ i.maint && i.maint ≤ 205
def collide (i : Input) : Bool := i.collision && i.dist < 50
def weatherBad (i : Input) : Bool :=
  (i.task == "spraying" && (i.weather == "rainy" || i.weather == "stormy")) || i.weather == "stormy"
def quorum (i : Input) : Bool :=
  (if i.fuel ≥ 30 then 1 else 0) + (if i.maint < 180 then 1 else 0) +
  (if i.equip then 1 else 0) + (if i.deadline then 1 else 0) ≥ (3 : Nat)

def facts (i : Input) : List Fact :=
  when (critical i) (fact "critical_zone") ++
  when (collide i) (fact "collision_zone") ++
  when (weatherBad i) (fact "weather_incompatible") ++
  when (i.fuel < 15) (fact "fuel_lt15") ++
  when (i.maint > 200) (fact "maint_gt200") ++
  when (quorum i) (fact "quorum") ++
  when (i.fuel < 30) (fact "fuel_lt30") ++
  when (i.maint ≥ 180) (fact "maint_ge180")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 1: critical zone -> maintenance", head := atom "maintenance_required", body := [atom "critical_zone"] },
  { name := "line 2: collision override", head := atom "abort_collision", body := [atom "collision_zone"],
    neg := [atom "critical_zone"] },
  { name := "line 3: weather incompatible", head := atom "abort_weather", body := [atom "weather_incompatible"],
    neg := [atom "critical_zone", atom "collision_zone"] },
  { name := "line 4: fuel < 15", head := atom "refuel_first", body := [atom "fuel_lt15"],
    neg := [atom "critical_zone", atom "collision_zone", atom "weather_incompatible"] },
  { name := "line 5: maintenance > 200", head := atom "maintenance_required", body := [atom "maint_gt200"],
    neg := [atom "critical_zone", atom "collision_zone", atom "weather_incompatible", atom "fuel_lt15"] },
  { name := "line 6: quorum met -> assign", head := atom "assign_task", body := [atom "quorum"],
    neg := [atom "critical_zone", atom "collision_zone", atom "weather_incompatible", atom "fuel_lt15", atom "maint_gt200"] },
  { name := "line 6: quorum met -> assign", head := atom "proceed", body := [atom "quorum"],
    neg := [atom "critical_zone", atom "collision_zone", atom "weather_incompatible", atom "fuel_lt15", atom "maint_gt200"] },
  { name := "line 7: no quorum, fuel < 30", head := atom "refuel_first", body := [atom "fuel_lt30"],
    neg := [atom "critical_zone", atom "collision_zone", atom "weather_incompatible", atom "fuel_lt15", atom "maint_gt200", atom "quorum"] },
  { name := "line 8: no quorum, maintenance >= 180", head := atom "maintenance_required", body := [atom "maint_ge180"],
    neg := [atom "critical_zone", atom "collision_zone", atom "weather_incompatible", atom "fuel_lt15", atom "maint_gt200", atom "quorum", atom "fuel_lt30"] },
  { name := "line 9: fallthrough abort_weather", head := atom "abort_weather", body := [],
    neg := [atom "critical_zone", atom "collision_zone", atom "weather_incompatible", atom "fuel_lt15", atom "maint_gt200", atom "quorum", atom "fuel_lt30", atom "maint_ge180"] }
]

def templates : Templates := [
  ("critical_zone", "fuel is 18-22 and maintenance hours 195-205"),
  ("collision_zone", "collision avoidance is active and nearest tractor is under 50 away"),
  ("weather_incompatible", "the weather rules out the task (stormy, or spraying in rain)"),
  ("fuel_lt15", "fuel is under 15"), ("maint_gt200", "maintenance hours are over 200"),
  ("quorum", "at least 3 of 4 readiness conditions hold"),
  ("fuel_lt30", "fuel is under 30"), ("maint_ge180", "maintenance hours are 180 or more"),
  ("maintenance_required", "decision: maintenance_required"), ("abort_collision", "decision: abort_collision"),
  ("abort_weather", "decision: abort_weather"), ("refuel_first", "decision: refuel_first"),
  ("assign_task", "decision: assign_task"), ("proceed", "can_proceed is true")]

def model : SpecModel :=
  { encode := encode, rules := rules, templates := templates,
    decisions := ["maintenance_required", "abort_collision", "abort_weather", "refuel_first", "assign_task", "proceed"] }

/-- The same function, written directly: (decision, can_proceed). -/
def direct (i : Input) : String × Bool :=
  if critical i then ("maintenance_required", false)
  else if collide i then ("abort_collision", false)
  else if weatherBad i then ("abort_weather", false)
  else if i.fuel < 15 then ("refuel_first", false)
  else if i.maint > 200 then ("maintenance_required", false)
  else if quorum i then ("assign_task", true)
  else if i.fuel < 30 then ("refuel_first", false)
  else if i.maint ≥ 180 then ("maintenance_required", false)
  else ("abort_weather", false)

/-- Q2: spraying in rain is never assigned. -/
theorem spraying_rain_never_proceeds (i : Input) (h1 : i.task = "spraying") (h2 : i.weather = "rainy") :
    (direct i).2 = false := by
  unfold direct weatherBad
  simp [h1, h2]
  split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all

/-- Q3 (as stated) is false: a concrete counterexample, in the critical zone. -/
theorem collision_always_aborts_fails :
    ¬ (∀ i : Input, collide i = true → (direct i).1 = "abort_collision") := by
  intro h
  have := h ⟨"tillage", "sunny", 20, 200, true, true, 10, true⟩ (by decide)
  revert this
  decide

/-- Q3 (corrected): collision zone gives abort_collision unless in the critical zone, in which case maintenance_required. -/
theorem collision_aborts_unless_critical (i : Input) (h : collide i = true) (hc : critical i = false) :
    direct i = ("abort_collision", false) := by
  unfold direct
  simp [h, hc]

theorem collision_violation_iff (i : Input) (h : collide i = true) :
    (direct i).1 ≠ "abort_collision" ↔ critical i = true := by
  unfold direct
  by_cases hc : critical i <;> simp [h, hc]
