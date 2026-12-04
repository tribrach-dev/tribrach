import SpecKit

/-!
# Smart irrigation control: `determine_irrigation_decision`

    def is_critical_stage(crop, stage):
        return stage == FLOWERING or (crop == TOMATOES and stage == MATURE)

    def determine_irrigation_decision(crop, stage, moisture_pct, target_min, sensor_status, water_available):
        is_critical = is_critical_stage(crop, stage)
        critically_dry = moisture_pct < target_min - 20
        if is_critical and critically_dry:                 # line A
            return (approved=True, emergency=True)
        needs_water = moisture_pct < target_min
        if not needs_water:                                # line B
            return (False, False)
        if sensor_status != WORKING:                       # line C
            return (False, False)
        return (water_available >= 100, False)             # line D

Moisture, target and water are floats in Python; the model uses integers (all
thresholds are strict/non-strict comparisons, so the integer grid covers the
boundaries; fractional values behave like their neighbours).
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  crop : String
  stage : String
  moisture : Int
  targetMin : Int
  sensor : String
  water : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { crop := ← getStr j "crop", stage := ← getStr j "stage", moisture := ← getInt j "moisture_pct",
         targetMin := ← getInt j "target_min", sensor := ← getStr j "sensor_status", water := ← getInt j "water_available" }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("crop", i.crop), ("stage", i.stage), ("moisture_pct", i.moisture), ("target_min", i.targetMin),
              ("sensor_status", i.sensor), ("water_available", i.water)]

def isCritical (i : Input) : Bool := i.stage == "flowering" || (i.crop == "tomatoes" && i.stage == "mature")
def criticallyDry (i : Input) : Bool := i.moisture < i.targetMin - 20
def needsWater (i : Input) : Bool := i.moisture < i.targetMin
def sensorOk (i : Input) : Bool := i.sensor == "working"
def sufficientWater (i : Input) : Bool := i.water ≥ 100

def facts (i : Input) : List Fact :=
  when (isCritical i) (fact "critical_stage") ++
  when (criticallyDry i) (fact "critically_dry") ++
  when (isCritical i && criticallyDry i) (fact "critical_override") ++
  when (needsWater i) (fact "needs_water") ++
  when (sensorOk i) (fact "sensor_ok") ++
  when (sufficientWater i) (fact "sufficient_water")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line A: critical stage and critically dry, approve as emergency", head := atom "approved", body := [atom "critical_override"] },
  { name := "line A: critical stage and critically dry, approve as emergency", head := atom "emergency", body := [atom "critical_override"] },
  { name := "line B: moisture at or above target, no irrigation", head := atom "denied", body := [], neg := [atom "needs_water"] },
  { name := "line C: needs water but sensor faulty, denied", head := atom "denied", body := [atom "needs_water"],
    neg := [atom "critical_override", atom "sensor_ok"] },
  { name := "line D: needs water, sensor ok, water >= 100, approved", head := atom "approved",
    body := [atom "needs_water", atom "sensor_ok", atom "sufficient_water"], neg := [atom "critical_override"] },
  { name := "line D: needs water, sensor ok, water < 100, denied", head := atom "denied",
    body := [atom "needs_water", atom "sensor_ok"], neg := [atom "critical_override", atom "sufficient_water"] }
]

def templates : Templates := [("critical_stage", "the stage is critical (flowering, or mature tomatoes)"),
  ("critically_dry", "moisture is below target_min - 20"), ("critical_override", "critical stage and critically dry"),
  ("needs_water", "moisture is below target_min"), ("sensor_ok", "the sensor is working"),
  ("sufficient_water", "water available is at least 100"),
  ("approved", "irrigation is approved"), ("emergency", "it is flagged emergency priority"),
  ("denied", "irrigation is not approved")]

def model : SpecModel := { encode, rules, templates, decisions := ["approved", "emergency", "denied"] }

/-- The same function, written directly: (approved, emergency_priority). -/
def direct (i : Input) : Bool × Bool :=
  if isCritical i && criticallyDry i then (true, true)
  else if !needsWater i then (false, false)
  else if !sensorOk i then (false, false)
  else (sufficientWater i, false)

/-- Q2: approval with a faulty sensor happens only through the critical override. -/
theorem faulty_approved_only_by_override (i : Input) (hs : i.sensor = "faulty")
    (h : (direct i).1 = true) : isCritical i = true ∧ criticallyDry i = true := by
  have hn : sensorOk i = false := by simp [sensorOk, hs]
  unfold direct at h
  cases hc : isCritical i <;> cases hd : criticallyDry i <;> simp_all

/-- ... and that override is reachable with a faulty sensor (witness). -/
theorem faulty_can_be_approved :
    ∃ i : Input, i.sensor = "faulty" ∧ direct i = (true, true) :=
  ⟨⟨"corn", "flowering", 0, 50, "faulty", 0⟩, rfl, by decide⟩

/-- Faulty sensor, not (critical and critically dry): never approved. -/
theorem faulty_without_override_denied (i : Input) (hs : i.sensor = "faulty")
    (h : ¬ (isCritical i = true ∧ criticallyDry i = true)) : (direct i).1 = false := by
  cases hb : (direct i).1
  · rfl
  · exact absurd (faulty_approved_only_by_override i hs hb) h

/-- Q3: for flowering crops, critically dry always approves (with emergency), whatever the sensor or water. -/
theorem flowering_critically_dry_approved (i : Input) (hf : i.stage = "flowering")
    (hd : criticallyDry i = true) : direct i = (true, true) := by
  have hc : isCritical i = true := by simp [isCritical, hf]
  simp [direct, hc, hd]

/-- Emergency priority implies approval, and only comes from the override. -/
theorem emergency_iff_override (i : Input) : (direct i).2 = true ↔ (isCritical i = true ∧ criticallyDry i = true) := by
  unfold direct
  cases hc : isCritical i <;> cases hd : criticallyDry i <;> simp <;> split <;> simp_all <;> split <;> simp_all
