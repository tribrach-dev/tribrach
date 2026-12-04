import SpecKit

/-!
# determine_monitoring_response (urban air quality monitoring network)

Model of `model.py`. `encode` computes every condition the code tests as a
given fact (only for readings that pass `is_reading_valid`; an invalid reading
returns early). Each branch that decides something is a rule named after the
Python function and branch.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Pollutant | pm25 | no2 | ozone | co | so2
  deriving Repr, DecidableEq, Inhabited
inductive Status | active | faulty | calibrating
  deriving Repr, DecidableEq, Inhabited
inductive Weather | clear | cloudy | rainy | windy | foggy
  deriving Repr, DecidableEq, Inhabited
inductive Lvl | normal | moderate | unhealthy | veryUnhealthy | hazardous
  deriving Repr, DecidableEq, Inhabited

structure Input where
  raw : Int
  pollutant : Pollutant
  status : Status
  drift : Int
  weather : Weather
  time : Int
deriving Repr, Inhabited

def pollutantOf : String → Except String Pollutant
  | "PM25" => .ok .pm25 | "NO2" => .ok .no2 | "Ozone" => .ok .ozone
  | "CO" => .ok .co | "SO2" => .ok .so2 | s => .error s!"unknown pollutant {s}"
def statusOf : String → Except String Status
  | "Active" => .ok .active | "Faulty" => .ok .faulty | "Calibrating" => .ok .calibrating
  | s => .error s!"unknown status {s}"
def weatherOf : String → Except String Weather
  | "Clear" => .ok .clear | "Cloudy" => .ok .cloudy | "Rainy" => .ok .rainy
  | "Windy" => .ok .windy | "Foggy" => .ok .foggy | s => .error s!"unknown weather {s}"

def Pollutant.name : Pollutant → String
  | .pm25 => "PM25" | .no2 => "NO2" | .ozone => "Ozone" | .co => "CO" | .so2 => "SO2"
def Status.name : Status → String
  | .active => "Active" | .faulty => "Faulty" | .calibrating => "Calibrating"
def Weather.name : Weather → String
  | .clear => "Clear" | .cloudy => "Cloudy" | .rainy => "Rainy" | .windy => "Windy" | .foggy => "Foggy"

def Input.ofJson (j : Json) : Except String Input := do
  pure { raw := ← getInt j "raw_reading", pollutant := ← pollutantOf (← getStr j "pollutant"),
         status := ← statusOf (← getStr j "sensor_status"), drift := ← getInt j "drift_factor",
         weather := ← weatherOf (← getStr j "weather"), time := ← getInt j "time_since_last_alert" }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("raw_reading", i.raw), ("pollutant", i.pollutant.name), ("sensor_status", i.status.name),
    ("drift_factor", i.drift), ("weather", i.weather.name), ("time_since_last_alert", i.time)]

/-! ## The Python, directly -/

/-- base_threshold, levels 1..4 = Moderate..Hazardous -/
def baseT : Pollutant → Nat → Int
  | .pm25, 1 => 15 | .pm25, 2 => 35 | .pm25, 3 => 75 | .pm25, 4 => 150
  | .no2, 1 => 25 | .no2, 2 => 50 | .no2, 3 => 100 | .no2, 4 => 200
  | .ozone, 1 => 100 | .ozone, 2 => 160 | .ozone, 3 => 240 | .ozone, 4 => 300
  | .co, 1 => 10 | .co, 2 => 20 | .co, 3 => 40 | .co, 4 => 60
  | .so2, 1 => 20 | .so2, 2 => 50 | .so2, 3 => 100 | .so2, 4 => 200
  | _, _ => 0

def wT (p : Pollutant) (n : Nat) (w : Weather) : Int :=
  let b := baseT p n
  match p, w with
  | .pm25, .foggy => (b * 4) / 5
  | .pm25, .rainy => (b * 13) / 10
  | .ozone, .clear => (b * 17) / 20
  | .no2, .windy => (b * 11) / 10
  | _, _ => b

def isValid (raw drift : Int) : Bool :=
  !(((148 ≤ raw && raw ≤ 152) && (98 ≤ drift && drift ≤ 102)) || drift < 80 || drift > 120)

def adjust (raw drift : Int) : Int := (raw * drift) / 100

def classify (r : Int) (p : Pollutant) (w : Weather) : Lvl :=
  if r ≥ wT p 4 w then .hazardous
  else if r ≥ wT p 3 w then .veryUnhealthy
  else if r ≥ wT p 2 w then .unhealthy
  else if r ≥ wT p 1 w then .moderate
  else .normal

def escalate : Lvl → Lvl
  | .normal => .moderate | .moderate => .unhealthy | .unhealthy => .veryUnhealthy
  | .veryUnhealthy => .hazardous | .hazardous => .hazardous

def driftOk (d : Int) : Bool := 90 ≤ d && d ≤ 110
def favorable (p : Pollutant) (w : Weather) : Bool :=
  (p == .pm25 && w == .rainy) || (p == .no2 && w == .windy)

def faultEsc (b : Lvl) (d : Int) (w : Weather) (p : Pollutant) (s : Status) : Lvl :=
  match s with
  | .active => b
  | .calibrating => .normal
  | .faulty =>
    if b == .hazardous then escalate b
    else if driftOk d && favorable p w then b
    else escalate b

def b2n (b : Bool) : Nat := if b then 1 else 0

def emergencyOf (l : Lvl) (w : Weather) (d t : Int) : Bool :=
  let c1 := l == .hazardous || l == .veryUnhealthy
  let c2 := w == .foggy
  let c3 := decide (d < 90) || decide (d > 110)
  let c4 := decide (t < 24)
  (b2n c1 + b2n c2 + b2n c3 + b2n c4) ≥ 2

/-- (final level, trigger_emergency, reading_valid, adjusted_reading) -/
def direct (i : Input) : Lvl × Bool × Bool × Int :=
  if !isValid i.raw i.drift then (.normal, false, false, 0)
  else
    let adj := adjust i.raw i.drift
    let f := faultEsc (classify adj i.pollutant i.weather) i.drift i.weather i.pollutant i.status
    (f, emergencyOf f i.weather i.drift i.time, true, adj)

/-! ## The same function as facts and rules -/

def facts (i : Input) : List Fact :=
  if !isValid i.raw i.drift then fact "invalid_reading" :: []
  else
    let base := classify (adjust i.raw i.drift) i.pollutant i.weather
    when (i.status == .active) (fact "active") ++
    when (i.status == .faulty) (fact "faulty") ++
    when (i.status == .calibrating) (fact "calibrating") ++
    when (base == .normal) (fact "base_normal") ++
    when (base == .moderate) (fact "base_moderate") ++
    when (base == .unhealthy) (fact "base_unhealthy") ++
    when (base == .veryUnhealthy) (fact "base_very_unhealthy") ++
    when (base == .hazardous) (fact "base_hazardous") ++
    when (driftOk i.drift && favorable i.pollutant i.weather) (fact "override_ok") ++
    when (i.weather == .foggy) (fact "foggy") ++
    when (i.drift < 90 || i.drift > 110) (fact "drift_out_of_range") ++
    when (i.time < 24) (fact "recent_alert")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def r (name : String) (head : String) (body : List String) (neg : List String := []) : Rule :=
  { name, head := atom head, body := body.map (atom ·), neg := neg.map (atom ·) }

def rules : List Rule := [
  r "determine_monitoring_response: invalid reading returns Normal" "level_normal" ["invalid_reading"],
  r "determine_monitoring_response: invalid reading, no emergency, adjusted 0" "reading_invalid" ["invalid_reading"],
  -- apply_fault_escalation
  r "apply_fault_escalation: Active keeps base level (Normal)" "level_normal" ["active", "base_normal"],
  r "apply_fault_escalation: Active keeps base level (Moderate)" "level_moderate" ["active", "base_moderate"],
  r "apply_fault_escalation: Active keeps base level (Unhealthy)" "level_unhealthy" ["active", "base_unhealthy"],
  r "apply_fault_escalation: Active keeps base level (VeryUnhealthy)" "level_very_unhealthy" ["active", "base_very_unhealthy"],
  r "apply_fault_escalation: Active keeps base level (Hazardous)" "level_hazardous" ["active", "base_hazardous"],
  r "apply_fault_escalation: Calibrating always reports Normal" "level_normal" ["calibrating"],
  r "apply_fault_escalation: Faulty at Hazardous always escalates (stays Hazardous)" "level_hazardous" ["faulty", "base_hazardous"],
  r "apply_fault_escalation: Faulty VeryUnhealthy escalates to Hazardous" "level_hazardous" ["faulty", "base_very_unhealthy"] ["override_ok"],
  r "apply_fault_escalation: Faulty Unhealthy escalates to VeryUnhealthy" "level_very_unhealthy" ["faulty", "base_unhealthy"] ["override_ok"],
  r "apply_fault_escalation: Faulty Moderate escalates to Unhealthy" "level_unhealthy" ["faulty", "base_moderate"] ["override_ok"],
  r "apply_fault_escalation: Faulty Normal escalates to Moderate" "level_moderate" ["faulty", "base_normal"] ["override_ok"],
  r "apply_fault_escalation: Faulty, drift ok and weather favorable, VeryUnhealthy kept" "level_very_unhealthy" ["faulty", "base_very_unhealthy", "override_ok"],
  r "apply_fault_escalation: Faulty, drift ok and weather favorable, Unhealthy kept" "level_unhealthy" ["faulty", "base_unhealthy", "override_ok"],
  r "apply_fault_escalation: Faulty, drift ok and weather favorable, Moderate kept" "level_moderate" ["faulty", "base_moderate", "override_ok"],
  r "apply_fault_escalation: Faulty, drift ok and weather favorable, Normal kept" "level_normal" ["faulty", "base_normal", "override_ok"],
  -- check_emergency_conditions: condition1 then pairs
  r "check_emergency_conditions: condition1 (Hazardous)" "severe_level" ["level_hazardous"],
  r "check_emergency_conditions: condition1 (VeryUnhealthy)" "severe_level" ["level_very_unhealthy"],
  r "check_emergency_conditions: severe level + foggy" "emergency" ["severe_level", "foggy"],
  r "check_emergency_conditions: severe level + drift out of 90-110" "emergency" ["severe_level", "drift_out_of_range"],
  r "check_emergency_conditions: severe level + alert within 24 h" "emergency" ["severe_level", "recent_alert"],
  r "check_emergency_conditions: foggy + drift out of 90-110" "emergency" ["foggy", "drift_out_of_range"],
  r "check_emergency_conditions: foggy + alert within 24 h" "emergency" ["foggy", "recent_alert"],
  r "check_emergency_conditions: drift out of 90-110 + alert within 24 h" "emergency" ["drift_out_of_range", "recent_alert"]
]

def templates : Templates := [
  ("invalid_reading", "the reading is invalid (dead zone 148-152 with drift 98-102, or drift < 80 or > 120)"),
  ("active", "the sensor is Active"), ("faulty", "the sensor is Faulty"), ("calibrating", "the sensor is Calibrating"),
  ("base_normal", "the drift-adjusted reading classifies as Normal"),
  ("base_moderate", "the drift-adjusted reading classifies as Moderate"),
  ("base_unhealthy", "the drift-adjusted reading classifies as Unhealthy"),
  ("base_very_unhealthy", "the drift-adjusted reading classifies as VeryUnhealthy"),
  ("base_hazardous", "the drift-adjusted reading classifies as Hazardous"),
  ("override_ok", "drift is within 90-110 and weather is favorable (PM25 rainy / NO2 windy)"),
  ("foggy", "the weather is Foggy"), ("drift_out_of_range", "drift is below 90 or above 110"),
  ("recent_alert", "the last alert was under 24 h ago"),
  ("level_normal", "the final level is Normal"), ("level_moderate", "the final level is Moderate"),
  ("level_unhealthy", "the final level is Unhealthy"), ("level_very_unhealthy", "the final level is VeryUnhealthy"),
  ("level_hazardous", "the final level is Hazardous"), ("severe_level", "the final level is Hazardous or VeryUnhealthy"),
  ("emergency", "the emergency protocol is triggered"), ("reading_invalid", "the response says reading_valid = false")]

def model : SpecModel :=
  { encode := encode, rules := rules, templates := templates,
    decisions := ["level_normal", "level_moderate", "level_unhealthy", "level_very_unhealthy", "level_hazardous",
                  "emergency", "reading_invalid"] }

/-! ## Theorems (about `direct`, the Python) -/

def finalLevel (i : Input) : Lvl :=
  faultEsc (classify (adjust i.raw i.drift) i.pollutant i.weather) i.drift i.weather i.pollutant i.status

theorem direct_valid (i : Input) (v : isValid i.raw i.drift = true) :
    direct i = (finalLevel i, emergencyOf (finalLevel i) i.weather i.drift i.time, true, adjust i.raw i.drift) := by
  simp [direct, v, finalLevel]

theorem direct_invalid (i : Input) (v : isValid i.raw i.drift = false) :
    direct i = (.normal, false, false, 0) := by
  simp [direct, v]

/-- Q3: whenever the response's final level is Hazardous and the last alert was under 24 h ago,
the emergency is triggered. (Holds for every input.) -/
theorem hazardous_recent_triggers (i : Input) (h : (direct i).1 = .hazardous) (t : i.time < 24) :
    (direct i).2.1 = true := by
  by_cases v : isValid i.raw i.drift = true
  · rw [direct_valid i v] at h ⊢
    simp only [] at h ⊢
    rw [h]
    simp [emergencyOf, b2n, t]
    split <;> split <;> simp_all <;> omega
  · have v' : isValid i.raw i.drift = false := by simpa using v
    rw [direct_invalid i v'] at h
    simp at h

theorem very_unhealthy_recent_triggers (i : Input) (h : (direct i).1 = .veryUnhealthy) (t : i.time < 24) :
    (direct i).2.1 = true := by
  by_cases v : isValid i.raw i.drift = true
  · rw [direct_valid i v] at h ⊢
    simp only [] at h ⊢
    rw [h]
    simp [emergencyOf, b2n, t]
    split <;> split <;> simp_all <;> omega
  · have v' : isValid i.raw i.drift = false := by simpa using v
    rw [direct_invalid i v'] at h
    simp at h

/-- Hazardous final level with no alert in the last 24 h: emergency iff foggy or drift outside 90-110. -/
theorem hazardous_not_recent (i : Input) (h : (direct i).1 = .hazardous) (t : ¬ i.time < 24) :
    (direct i).2.1 = true ↔ (i.weather = .foggy ∨ i.drift < 90 ∨ i.drift > 110) := by
  by_cases v : isValid i.raw i.drift = true
  · rw [direct_valid i v] at h ⊢
    simp only [] at h ⊢
    rw [h]
    by_cases a : i.weather = .foggy <;> by_cases b : i.drift < 90 <;> by_cases c : i.drift > 110 <;>
      simp [emergencyOf, b2n, t, a, b, c]
  · have v' : isValid i.raw i.drift = false := by simpa using v
    rw [direct_invalid i v'] at h
    simp at h

/-- Q2: a Calibrating sensor always reports Normal. -/
theorem calibrating_level_normal (i : Input) (h : i.status = .calibrating) : (direct i).1 = .normal := by
  by_cases v : isValid i.raw i.drift = true
  · rw [direct_valid i v]
    simp [finalLevel, faultEsc, h]
  · have v' : isValid i.raw i.drift = false := by simpa using v
    rw [direct_invalid i v']

/-- Q2: a Calibrating sensor triggers the emergency iff the reading is valid and at least two of
foggy / drift outside 90-110 / alert under 24 h ago hold. -/
theorem calibrating_emergency_iff (i : Input) (h : i.status = .calibrating) :
    (direct i).2.1 = true ↔
      (isValid i.raw i.drift = true ∧
       (b2n (i.weather == .foggy) + b2n (decide (i.drift < 90) || decide (i.drift > 110)) + b2n (decide (i.time < 24)) ≥ 2)) := by
  by_cases v : isValid i.raw i.drift = true
  · rw [direct_valid i v]
    simp only [finalLevel, faultEsc, h, emergencyOf, v, true_and]
    by_cases a : i.weather = .foggy <;> by_cases b : i.drift < 90 <;> by_cases c : i.drift > 110 <;>
      by_cases d : i.time < 24 <;> simp [a, b, c, d, b2n]
  · have v' : isValid i.raw i.drift = false := by simpa using v
    rw [direct_invalid i v']
    simp [v]

/-! ## Reading-level version of the Q3 property (it does NOT hold) -/

/-- Concrete violation 1: Calibrating sensor, Hazardous-class reading (PM25 200 > 150), alert 5 h ago. -/
example : direct ⟨200, .pm25, .calibrating, 100, .clear, 5⟩ = (.normal, false, true, 200) := by decide

/-- Concrete violation 2: dead zone (PM25 150, drift 100) makes the reading invalid. -/
example : direct ⟨150, .pm25, .active, 100, .clear, 5⟩ = (.normal, false, false, 0) := by decide

/-- Concrete violation 3: alert exactly 24 h ago is not "recent". -/
example : direct ⟨200, .pm25, .active, 100, .clear, 24⟩ = (.hazardous, false, true, 200) := by decide

/-- Exactly when the reading-level property fails: the drift-adjusted reading is in the Hazardous
class and the last alert was under 24 h ago, yet there is no emergency, iff the reading is invalid, or
the sensor is Calibrating with clear-of-fog weather and drift within 90-110. -/
theorem hazardous_reading_recent_violation (i : Input)
    (hz : classify (adjust i.raw i.drift) i.pollutant i.weather = .hazardous) (t : i.time < 24) :
    (direct i).2.1 = false ↔
      (isValid i.raw i.drift = false ∨
       (i.status = .calibrating ∧ i.weather ≠ .foggy ∧ 90 ≤ i.drift ∧ i.drift ≤ 110)) := by
  by_cases v : isValid i.raw i.drift = true
  · rw [direct_valid i v]
    have v' : ¬ isValid i.raw i.drift = false := by simpa using v
    simp only [v', finalLevel]
    cases hs : i.status <;> simp [faultEsc, hz, emergencyOf, b2n, t]
    simp [escalate]
  · have v' : isValid i.raw i.drift = false := by simpa using v
    rw [direct_invalid i v']
    simp [v']

#print axioms hazardous_recent_triggers
#print axioms calibrating_emergency_iff
#print axioms hazardous_reading_recent_violation
