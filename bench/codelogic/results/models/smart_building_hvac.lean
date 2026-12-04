import SpecKit

/-!
# smart_building_hvac: `determine_hvac_control` as rules

Python modelled: model.py (`classify_temp_need`, `in_dead_zone`,
`apply_emergency_mode`, `count_energy_constraints`, `determine_hvac_control`).

Input units. `temp_diff` is a float in Python and its thresholds (2, 3, 4)
leave an open interval (3, 4) and (2, 3), so it is given here in tenths:
`temp_diff10 = 30` is `temp_diff == 3`, `35` is 3.5. The other numbers
(battery, power, hours) are only compared with integer thresholds in the
code, so every class of real value has an integer representative.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  temp_diff10 : Int
  season : String          -- "Summer" | "Winter"
  occupancy : String       -- "Empty" | "Occupied"
  emergency : String       -- "NoEmergency" | "FireAlarm" | "MaintenanceMode"
  battery : Int
  power : Int
  external_power : Bool
  hours : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { temp_diff10 := ← getInt j "temp_diff10", season := ← getStr j "season",
         occupancy := ← getStr j "occupancy", emergency := ← getStr j "emergency",
         battery := ← getInt j "battery", power := ← getInt j "power",
         external_power := ← getBool j "external_power", hours := ← getInt j "hours" }

def Input.toJson (i : Input) : Json := Json.mkObj [("temp_diff10", i.temp_diff10), ("season", i.season),
  ("occupancy", i.occupancy), ("emergency", i.emergency), ("battery", i.battery), ("power", i.power),
  ("external_power", i.external_power), ("hours", i.hours)]

/-- Every condition the code tests, as a given fact. -/
def facts (i : Input) : List Fact :=
  when (i.occupancy == "Empty") (fact "empty") ++
  when (i.occupancy == "Occupied") (fact "occupied") ++
  when (i.season == "Summer") (fact "summer") ++
  when (i.season == "Winter") (fact "winter") ++
  when (i.temp_diff10 ≥ 40) (fact "diff_ge4") ++
  when (i.temp_diff10 ≥ 20) (fact "diff_ge2") ++
  when (i.temp_diff10 == 30) (fact "dead_zone") ++
  when (i.emergency == "FireAlarm") (fact "fire") ++
  when (i.emergency == "MaintenanceMode") (fact "maintenance") ++
  when (i.emergency == "NoEmergency") (fact "no_emergency") ++
  when (i.emergency != "NoEmergency") (fact "in_emergency") ++
  when (i.battery < 10 && i.hours > 10000) (fact "critical_overdue") ++
  when (i.battery ≥ 50 && i.hours < 9000) (fact "maint_ok") ++
  when (i.hours > 10000) (fact "hours_gt_10000") ++
  when ((i.battery < 30 : Bool).toNat + (i.power > 5000 : Bool).toNat + (!i.external_power : Bool).toNat ≥ 2)
    (fact "energy_quorum")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  -- Step 2: base mode
  { name := "step 2: empty building -> base Off", head := atom "base_off", body := [atom "empty"] },
  { name := "step 2: occupied, diff < 2 -> base Ventilation", head := atom "base_vent",
    body := [atom "occupied"], neg := [atom "diff_ge2"] },
  { name := "step 2: occupied, diff in [2,4), dead zone (=3) -> base Ventilation", head := atom "base_vent",
    body := [atom "occupied", atom "diff_ge2", atom "dead_zone"] },
  { name := "step 2: winter, diff >= 4 -> base Heating", head := atom "base_heat",
    body := [atom "occupied", atom "winter", atom "diff_ge4"] },
  { name := "step 2: winter, diff in [2,4) and not 3 -> base Heating", head := atom "base_heat",
    body := [atom "occupied", atom "winter", atom "diff_ge2"], neg := [atom "diff_ge4", atom "dead_zone"] },
  { name := "step 2: summer, diff >= 4 -> base Cooling", head := atom "base_cool",
    body := [atom "occupied", atom "summer", atom "diff_ge4"] },
  { name := "step 2: summer, diff in [2,4) and not 3 -> base Cooling", head := atom "base_cool",
    body := [atom "occupied", atom "summer", atom "diff_ge2"], neg := [atom "diff_ge4", atom "dead_zone"] },
  -- Step 3: emergency overrides
  { name := "step 3: fire, battery < 10 and hours > 10000 -> Off", head := atom "after_off",
    body := [atom "fire", atom "critical_overdue"] },
  { name := "step 3: fire (not critical+overdue) -> Emergency", head := atom "after_emergency",
    body := [atom "fire"], neg := [atom "critical_overdue"] },
  { name := "step 3: maintenance, battery >= 50 and hours < 9000 -> Ventilation", head := atom "after_vent",
    body := [atom "maintenance", atom "maint_ok"] },
  { name := "step 3: maintenance otherwise -> Off", head := atom "after_off",
    body := [atom "maintenance"], neg := [atom "maint_ok"] },
  { name := "step 3: no emergency keeps base Off", head := atom "after_off",
    body := [atom "no_emergency", atom "base_off"] },
  { name := "step 3: no emergency keeps base Ventilation", head := atom "after_vent",
    body := [atom "no_emergency", atom "base_vent"] },
  { name := "step 3: no emergency keeps base Heating", head := atom "after_heat",
    body := [atom "no_emergency", atom "base_heat"] },
  { name := "step 3: no emergency keeps base Cooling", head := atom "after_cool",
    body := [atom "no_emergency", atom "base_cool"] },
  -- Step 4: energy quorum
  { name := "step 4: Emergency is never downgraded", head := atom "emergency", body := [atom "after_emergency"] },
  { name := "step 4: Off stays Off", head := atom "off", body := [atom "after_off"] },
  { name := "step 4: Ventilation stays Ventilation", head := atom "ventilation", body := [atom "after_vent"] },
  { name := "step 4: Heating kept (fewer than 2 energy constraints)", head := atom "heating",
    body := [atom "after_heat"], neg := [atom "energy_quorum"] },
  { name := "step 4: Cooling kept (fewer than 2 energy constraints)", head := atom "cooling",
    body := [atom "after_cool"], neg := [atom "energy_quorum"] },
  { name := "step 4: Heating downgraded to Ventilation (2+ energy constraints)", head := atom "ventilation",
    body := [atom "after_heat", atom "energy_quorum"] },
  { name := "step 4: Cooling downgraded to Ventilation (2+ energy constraints)", head := atom "ventilation",
    body := [atom "after_cool", atom "energy_quorum"] },
  -- Step 6: override flag
  { name := "step 6: Off during fire alarm requires override", head := atom "requires_override",
    body := [atom "after_off", atom "fire"] },
  { name := "step 6: hours > 10000 during any emergency state requires override", head := atom "requires_override",
    body := [atom "hours_gt_10000", atom "in_emergency"] }
]

def templates : Templates := [
  ("empty", "the building is empty"), ("occupied", "the building is occupied"),
  ("summer", "the season is Summer"), ("winter", "the season is Winter"),
  ("diff_ge4", "temp_diff >= 4"), ("diff_ge2", "temp_diff >= 2"), ("dead_zone", "temp_diff is exactly 3 (dead zone)"),
  ("fire", "FireAlarm is active"), ("maintenance", "MaintenanceMode is active"),
  ("no_emergency", "no emergency state"), ("in_emergency", "an emergency state is active (fire or maintenance)"),
  ("critical_overdue", "battery < 10 and maintenance hours > 10000"),
  ("maint_ok", "battery >= 50 and maintenance hours < 9000"),
  ("hours_gt_10000", "maintenance hours > 10000"),
  ("energy_quorum", "at least 2 of: battery < 30, power > 5000, no external power"),
  ("base_off", "the base mode is Off"), ("base_vent", "the base mode is Ventilation"),
  ("base_heat", "the base mode is Heating"), ("base_cool", "the base mode is Cooling"),
  ("after_off", "the mode after emergency logic is Off"), ("after_vent", "the mode after emergency logic is Ventilation"),
  ("after_heat", "the mode after emergency logic is Heating"), ("after_cool", "the mode after emergency logic is Cooling"),
  ("after_emergency", "the mode after emergency logic is Emergency"),
  ("off", "the final mode is Off (fan 0)"), ("ventilation", "the final mode is Ventilation (fan 40)"),
  ("heating", "the final mode is Heating (fan 70)"), ("cooling", "the final mode is Cooling (fan 80)"),
  ("emergency", "the final mode is Emergency (fan 100)"),
  ("requires_override", "manual override is required")]

def model : SpecModel := { encode := encode, rules := rules, templates := templates, decisions := ["off", "ventilation", "heating", "cooling", "emergency", "requires_override"] }

/-! ## The same function, written directly -/

inductive Mode | off | ventilation | heating | cooling | emergency
deriving Repr, DecidableEq

def Mode.name : Mode → String
  | .off => "off" | .ventilation => "ventilation" | .heating => "heating"
  | .cooling => "cooling" | .emergency => "emergency"

def Mode.fan : Mode → Nat
  | .off => 0 | .emergency => 100 | .ventilation => 40 | .heating => 70 | .cooling => 80

def baseMode (i : Input) : Mode :=
  if i.occupancy == "Empty" then .off
  else if i.occupancy == "Occupied" then
    if i.temp_diff10 ≥ 20 then
      if i.temp_diff10 == 30 then .ventilation
      else if i.season == "Summer" then .cooling
      else if i.season == "Winter" then .heating
      else .ventilation
    else .ventilation
  else .ventilation   -- unreachable for valid enums (classify returns Comfortable)

def afterEmergency (i : Input) : Mode :=
  if i.emergency == "FireAlarm" then
    (if i.battery < 10 && i.hours > 10000 then .off else .emergency)
  else if i.emergency == "MaintenanceMode" then
    (if i.battery ≥ 50 && i.hours < 9000 then .ventilation else .off)
  else baseMode i

def quorum (i : Input) : Bool :=
  (i.battery < 30 : Bool).toNat + (i.power > 5000 : Bool).toNat + (!i.external_power : Bool).toNat ≥ 2

def finalMode (i : Input) : Mode :=
  let m := afterEmergency i
  if quorum i then
    (match m with | .heating => .ventilation | .cooling => .ventilation | m => m)
  else m

def overrideNeeded (i : Input) : Bool :=
  (finalMode i == .off && i.emergency == "FireAlarm") || (i.hours > 10000 && i.emergency != "NoEmergency")

def direct (i : Input) : Mode × Bool := (finalMode i, overrideNeeded i)

/-! ## Theorems (for every input, including invalid strings) -/

theorem fire_after (i : Input) (h : i.emergency = "FireAlarm") :
    afterEmergency i = if (i.battery < 10 ∧ i.hours > 10000) then .off else .emergency := by
  unfold afterEmergency
  by_cases hc : (i.battery < 10 ∧ i.hours > 10000) <;> simp [h, hc]

/-- Fire alarm: final mode is the mode after emergency logic (the quorum never touches Off or Emergency). -/
theorem fire_final (i : Input) (h : i.emergency = "FireAlarm") :
    finalMode i = if (i.battery < 10 ∧ i.hours > 10000) then .off else .emergency := by
  have := fire_after i h
  unfold finalMode
  by_cases hc : (i.battery < 10 ∧ i.hours > 10000)
  · simp only [hc, ite_true] at this ⊢; rw [this]; split <;> rfl
  · simp only [hc, ite_false] at this ⊢; rw [this]; split <;> rfl

/-- The asked safety property, for every input. -/
theorem fire_safety (i : Input) (h : i.emergency = "FireAlarm") :
    finalMode i = .emergency ∨ (finalMode i = .off ∧ overrideNeeded i = true) := by
  rw [fire_final i h]
  by_cases hc : (i.battery < 10 ∧ i.hours > 10000)
  · right; simp [hc, overrideNeeded, fire_final i h, h]
  · left; simp [hc]

/-- During a fire alarm: Off exactly when battery < 10 and hours > 10000, else Emergency. -/
theorem fire_off_iff (i : Input) (h : i.emergency = "FireAlarm") :
    finalMode i = .off ↔ (i.battery < 10 ∧ i.hours > 10000) := by
  rw [fire_final i h]
  by_cases hc : (i.battery < 10 ∧ i.hours > 10000) <;> simp [hc]

theorem baseMode_ne_emergency (i : Input) : baseMode i ≠ .emergency := by
  unfold baseMode
  repeat' split
  all_goals simp

theorem final_emergency_iff (i : Input) : finalMode i = .emergency ↔ afterEmergency i = .emergency := by
  unfold finalMode
  generalize afterEmergency i = m
  split <;> cases m <;> simp

/-- Emergency mode is selected only during a fire alarm. -/
theorem emergency_only_in_fire (i : Input) (h : finalMode i = .emergency) : i.emergency = "FireAlarm" := by
  rw [final_emergency_iff] at h
  unfold afterEmergency at h
  by_cases hf : i.emergency = "FireAlarm"
  · exact hf
  · have h1 : (i.emergency == "FireAlarm") = false := by simpa using hf
    have h2 : (i.emergency == "FireAlarm") = false := h1
    by_cases hm : i.emergency = "MaintenanceMode"
    · simp [h2, hm] at h
      split at h <;> simp at h
    · have h3 : (i.emergency == "MaintenanceMode") = false := by simpa using hm
      simp [h2, h3] at h
      exact absurd h (baseMode_ne_emergency i)

/-- Under fire alarm, Off always comes with the override flag (so never Off without it). -/
theorem fire_off_needs_override (i : Input) (h : i.emergency = "FireAlarm") (ho : finalMode i = .off) :
    overrideNeeded i = true := by
  simp [overrideNeeded, ho, h]

/-- Maintenance mode never gives Emergency, Heating or Cooling. -/
theorem maintenance_only_off_or_vent (i : Input) (h : i.emergency = "MaintenanceMode") :
    finalMode i = .off ∨ finalMode i = .ventilation := by
  unfold finalMode afterEmergency
  by_cases hc : (i.battery ≥ 50 ∧ i.hours < 9000) <;> simp [h, hc] <;> split <;> simp_all
