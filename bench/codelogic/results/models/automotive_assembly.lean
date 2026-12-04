import SpecKit

/-!
# automotive_assembly: determine_station_processing as rules

Python (model.py) order of checks:
1. invalid config (dead zone maintenance 48..52 with workers 1..2, or any negative) -> InvalidConfig
2. emergency (FAULTY, or defect_rate > 15; safety_violations is hardcoded 0) -> EmergencyStop
3. equipment != OPERATIONAL -> EquipmentDown
4. worker_count == 0 -> InsufficientWorkers
5. otherwise ProcessApproved, time = base * (1.2 if maint<=10, 1.1 if <=30, else 1), integer division on the surcharge
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  station : String
  vehicle : String
  equipment : String
  maintenance_due : Int
  worker_count : Int
  defect_rate : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { station := ← getStr j "station", vehicle := ← getStr j "vehicle", equipment := ← getStr j "equipment",
         maintenance_due := ← getInt j "maintenance_due", worker_count := ← getInt j "worker_count",
         defect_rate := ← getInt j "defect_rate" }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("station", i.station), ("vehicle", i.vehicle), ("equipment", i.equipment),
    ("maintenance_due", i.maintenance_due), ("worker_count", i.worker_count), ("defect_rate", i.defect_rate)]

def baseTime (station vehicle : String) : Int :=
  if station == "QualityControl" then 20
  else match station, vehicle with
  | "BodyWelding", "Sedan" => 45 | "BodyWelding", "SUV" => 60 | "BodyWelding", "Truck" => 75
  | "EngineInstall", "Sedan" => 30 | "EngineInstall", "SUV" => 40 | "EngineInstall", "Truck" => 50
  | "PaintBooth", "Sedan" => 90 | "PaintBooth", "SUV" => 110 | "PaintBooth", "Truck" => 130
  | _, _ => 0

def adjusted (base maint : Int) : Int :=
  if maint ≤ 10 then base + base * 20 / 100
  else if maint ≤ 30 then base + base * 10 / 100
  else base

def invalidCfg (i : Input) : Bool :=
  (decide (48 ≤ i.maintenance_due) && decide (i.maintenance_due ≤ 52) && decide (1 ≤ i.worker_count) && decide (i.worker_count ≤ 2))
  || decide (i.maintenance_due < 0) || decide (i.worker_count < 0)

def facts (i : Input) : List Fact :=
  when (invalidCfg i) (fact "invalid") ++
  when (i.equipment == "Faulty") (fact "faulty") ++
  when (i.defect_rate > 15) (fact "defect_high") ++
  when (i.equipment != "Operational") (fact "not_operational") ++
  when (i.worker_count == 0) (fact "no_workers") ++
  [fact "time_if" [toString (adjusted (baseTime i.station i.vehicle) i.maintenance_due)]]

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 'if not valid': invalid config", head := atom "invalid_config", body := [atom "invalid"] },
  { name := "line 'emergency': faulty equipment stops", head := atom "emergency_stop", body := [atom "faulty"], neg := [atom "invalid"] },
  { name := "line 'emergency': defect rate over 15 stops", head := atom "emergency_stop", body := [atom "defect_high"], neg := [atom "invalid"] },
  { name := "line 'not OPERATIONAL': equipment down", head := atom "equipment_down", body := [atom "not_operational"],
    neg := [atom "invalid", atom "faulty", atom "defect_high"] },
  { name := "line 'worker_count == 0': insufficient workers", head := atom "insufficient_workers", body := [atom "no_workers"],
    neg := [atom "invalid", atom "not_operational", atom "defect_high"] },
  { name := "line 'can process': approved", head := atom "process_approved", body := [],
    neg := [atom "invalid", atom "not_operational", atom "defect_high", atom "no_workers"] },
  { name := "line 'adjusted_time': time of approved vehicle", head := atom "time" [v "T"],
    body := [atom "process_approved", atom "time_if" [v "T"]] }
]

def templates : Templates := [("invalid", "config invalid (dead zone or negative input)"), ("faulty", "equipment is Faulty"),
  ("defect_high", "defect rate is over 15"), ("not_operational", "equipment is not Operational"),
  ("no_workers", "worker count is 0"), ("time_if", "the adjusted time would be {0} min"),
  ("invalid_config", "InvalidConfig"), ("emergency_stop", "EmergencyStop"), ("equipment_down", "EquipmentDown"),
  ("insufficient_workers", "InsufficientWorkers"), ("process_approved", "ProcessApproved"), ("time", "processing time {0} min")]

def model : SpecModel := { encode, rules, templates, decisions := ["invalid_config", "emergency_stop", "equipment_down", "insufficient_workers", "process_approved", "time"] }

/-- Direct version: (decision, can_process, time). -/
def direct (i : Input) : String × Bool × Int :=
  if invalidCfg i then ("invalid_config", false, 0)
  else if i.equipment == "Faulty" || i.defect_rate > 15 then ("emergency_stop", false, 0)
  else if i.equipment != "Operational" then ("equipment_down", false, 0)
  else if i.worker_count == 0 then ("insufficient_workers", false, 0)
  else ("process_approved", true, adjusted (baseTime i.station i.vehicle) i.maintenance_due)

/-! ## Theorems -/

/-- Q3: emergency halt (Faulty or defect > 15) never processes, for every input. -/
theorem emergency_never_processes (i : Input) (h : i.equipment = "Faulty" ∨ i.defect_rate > 15) :
    (direct i).2.1 = false := by
  unfold direct
  have : (i.equipment == "Faulty" || decide (i.defect_rate > 15)) = true := by
    rcases h with h | h <;> simp [h]
  by_cases h1 : invalidCfg i = true
  · simp [h1]
  · simp [h1, this]

/-- Whenever the decision is EmergencyStop, nothing is processed. -/
theorem emergency_decision_no_process (i : Input) : (direct i).1 = "emergency_stop" → (direct i).2.1 = false := by
  unfold direct
  by_cases h1 : invalidCfg i = true
  · simp [h1]
  by_cases h2 : (i.equipment == "Faulty" || decide (i.defect_rate > 15)) = true
  · simp [h1, h2]
  by_cases h3 : (i.equipment != "Operational") = true
  · simp [h1, h2, h3]
  by_cases h4 : (i.worker_count == 0) = true <;> simp [h1, h2, h3, h4]

/-- Q2: Operational equipment reaches EmergencyStop exactly when the config is valid and defect_rate > 15. -/
theorem operational_emergency_iff (i : Input) (h : i.equipment = "Operational") :
    (direct i).1 = "emergency_stop" ↔ (invalidCfg i = false ∧ i.defect_rate > 15) := by
  unfold direct
  by_cases h1 : invalidCfg i = true
  · simp [h1]
  by_cases h2 : i.defect_rate > 15
  · simp [h, h1, h2]
  have h2' : ¬ (15 < i.defect_rate) := h2
  by_cases h4 : (i.worker_count == 0) = true <;> simp [h, h1, h2', h4]
