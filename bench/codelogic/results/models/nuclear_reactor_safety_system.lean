import SpecKit

/-!
# nuclear_reactor_safety_system: `determine_safety_response` as rules

Models `../model.py`. Line numbers in rule names are lines of that file.

Numbers: the Python takes floats, and every threshold in it is a whole number.
The model takes each reading in HALF-UNITS: `y = 2·⌊x⌋` if `x` is a whole number,
`2·⌊x⌋ + 1` if it lies strictly between two whole numbers. Then `x ≥ c`, `x > c`,
`x < c`, `x ≤ c` agree exactly with `y ≥ 2c`, `y > 2c`, `y < 2c`, `y ≤ 2c`, so no
float behaviour is lost (e.g. 617.99 is 1235, and is below 618 = 1236). All
constants in the conditions below are therefore doubled (`1300` is 650 °C).

`encode` computes each condition the code tests as a given fact. Derived
predicates: `base_*` (classify_severity), `rec_*` (the recommended state after
the operator override, or the current state if the reading is invalid), and the
decisions `scram`, `eccs`, `isolate`, `response_invalid`.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive St | shutdown | hotStandby | powerOperation | emergencyShutdown
deriving Repr, DecidableEq, Inhabited

inductive Sys | operational | degraded | failed
deriving Repr, DecidableEq, Inhabited

inductive Ov | noOverride | suppressAlarm | delayScram | bypassInterlock | maintenanceMode
deriving Repr, DecidableEq, Inhabited

def St.name : St → String
  | .shutdown => "Shutdown" | .hotStandby => "HotStandby"
  | .powerOperation => "PowerOperation" | .emergencyShutdown => "EmergencyShutdown"
def Sys.name : Sys → String
  | .operational => "Operational" | .degraded => "Degraded" | .failed => "Failed"
def Ov.name : Ov → String
  | .noOverride => "NoOverride" | .suppressAlarm => "SuppressAlarm" | .delayScram => "DelayScram"
  | .bypassInterlock => "BypassInterlock" | .maintenanceMode => "MaintenanceMode"

def St.ofName? (s : String) : Option St :=
  [St.shutdown, .hotStandby, .powerOperation, .emergencyShutdown].find? (·.name == s)
def Sys.ofName? (s : String) : Option Sys :=
  [Sys.operational, .degraded, .failed].find? (·.name == s)
def Ov.ofName? (s : String) : Option Ov :=
  [Ov.noOverride, .suppressAlarm, .delayScram, .bypassInterlock, .maintenanceMode].find? (·.name == s)

structure Input where
  temp : Int
  pres : Int
  flux : Int
  rad : Int
  rods : Int
  xenon : Int
  time : Int
  sys : Sys
  ov : Ov
  cur : St
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  let pick {α} (k : String) (f : String → Option α) : Except String α := do
    let s ← getStr j k
    match f s with
    | some a => pure a
    | none => throw s!"bad value for {k}: {s}"
  pure { temp := ← getInt j "temperature", pres := ← getInt j "pressure", flux := ← getInt j "neutron_flux",
         rad := ← getInt j "radiation_level", rods := ← getInt j "control_rod_insertion",
         xenon := ← getInt j "xenon_level", time := ← getInt j "time_since_last_scram",
         sys := ← pick "safety_system_status" Sys.ofName?, ov := ← pick "operator_override" Ov.ofName?,
         cur := ← pick "current_state" St.ofName? }

def Input.toJson (i : Input) : Json := Json.mkObj [
  ("temperature", i.temp), ("pressure", i.pres), ("neutron_flux", i.flux), ("radiation_level", i.rad),
  ("control_rod_insertion", i.rods), ("xenon_level", i.xenon), ("time_since_last_scram", i.time),
  ("safety_system_status", i.sys.name), ("operator_override", i.ov.name), ("current_state", i.cur.name)]

/-! ## Conditions, shared by the facts and the direct function -/

def deadBoth (i : Input) : Bool := (1236 ≤ i.temp && i.temp ≤ 1244) && (4780 ≤ i.pres && i.pres ≤ 4820)
def deadXenon (i : Input) : Bool := i.xenon > 60 && (1236 ≤ i.temp && i.temp ≤ 1244) && i.pres ≥ 4800

def b (x : Bool) : Nat := if x then 1 else 0
def critCount (i : Input) : Nat := b (i.temp ≥ 1300) + b (i.pres ≥ 5000) + b (i.flux ≥ 210) + b (i.rad ≥ 200)
def highCount (i : Input) : Nat := b (i.temp ≥ 1240) + b (i.pres ≥ 4800) + b (i.flux ≥ 206) + b (i.rad ≥ 160)

def recentXenonCc1 (i : Input) : Bool := i.time < 24 && critCount i ≥ 1 && i.xenon ≥ 50
def combo (i : Input) : Bool := i.temp ≥ 1240 && i.pres ≥ 4800 && i.temp ≥ 1280 && i.pres ≥ 4900
def marginalRods (i : Input) : Bool := (i.temp < 1300 && i.pres < 5000) && i.rods ≥ 140

def facts (i : Input) : List Fact :=
  when (deadBoth i) (fact "dz_both") ++
  when (deadXenon i) (fact "dz_xenon") ++
  when (deadBoth i || deadXenon i) (fact "dead_zone") ++
  when (critCount i ≥ 2) (fact "cc2") ++
  when (recentXenonCc1 i) (fact "recent_xenon_cc1") ++
  when (combo i) (fact "combo") ++
  when (critCount i ≥ 1 && highCount i ≥ 4) (fact "cc1_hc4") ++
  when (critCount i ≥ 1) (fact "cc1") ++
  when (highCount i ≥ 3) (fact "hc3") ++
  when (highCount i ≥ 1) (fact "hc1") ++
  when (i.ov == .noOverride) (fact "ov_none") ++
  when (i.ov == .suppressAlarm) (fact "ov_suppress") ++
  when (i.ov == .delayScram) (fact "ov_delay") ++
  when (i.ov == .bypassInterlock) (fact "ov_bypass") ++
  when (i.ov == .maintenanceMode) (fact "ov_maint") ++
  when (marginalRods i) (fact "marginal_rods") ++
  when (i.sys == .operational) (fact "sys_operational") ++
  when (i.sys == .degraded) (fact "sys_degraded") ++
  when (i.sys == .failed) (fact "sys_failed") ++
  when (i.cur == .shutdown) (fact "cur_shutdown") ++
  when (i.cur == .hotStandby) (fact "cur_hot_standby") ++
  when (i.cur == .powerOperation) (fact "cur_power_operation") ++
  when (i.cur == .emergencyShutdown) (fact "cur_emergency_shutdown") ++
  when (i.time < 12 && i.xenon ≥ 50) (fact "scram6_xenon_high") ++
  when (i.time < 24) (fact "time_lt_12") ++
  when (i.temp ≥ 1240) (fact "temp_ge_620") ++
  when (i.temp ≥ 1300) (fact "temp_critical") ++
  when (i.xenon ≥ 50) (fact "xenon_high") ++
  when (i.rad ≥ 160) (fact "rad_high") ++
  when (i.pres ≥ 3000) (fact "pres_ge_1500")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

/-- `rec_<state>` derived from `base_<state>` under one override. -/
def keep (ov : String) (line : String) (sts : List String) : List Rule :=
  sts.map fun s => { name := s!"{line}: {ov} leaves {s} as it is", head := atom s!"rec_{s}",
                     body := [atom s!"base_{s}", atom ov] }

def rules : List Rule :=
  -- dead zone (lines 80-81, 308)
  [ { name := "line 80: temperature and pressure both ambiguous: reading invalid", head := atom "response_invalid", body := [atom "dz_both"] },
    { name := "line 81: xenon > 30 with ambiguous temperature, pressure >= 2400: reading invalid", head := atom "response_invalid", body := [atom "dz_xenon"], neg := [atom "dz_both"] },
    { name := "line 308: invalid reading keeps current state (Shutdown)", head := atom "rec_shutdown", body := [atom "dead_zone", atom "cur_shutdown"] },
    { name := "line 308: invalid reading keeps current state (HotStandby)", head := atom "rec_hot_standby", body := [atom "dead_zone", atom "cur_hot_standby"] },
    { name := "line 308: invalid reading keeps current state (PowerOperation)", head := atom "rec_power_operation", body := [atom "dead_zone", atom "cur_power_operation"] },
    { name := "line 308: invalid reading keeps current state (EmergencyShutdown)", head := atom "rec_emergency_shutdown", body := [atom "dead_zone", atom "cur_emergency_shutdown"] },
  -- classify_severity (lines 117-135)
    { name := "line 117: two or more critical readings", head := atom "base_emergency_shutdown", body := [atom "cc2"], neg := [atom "dead_zone"] },
    { name := "line 120: recent SCRAM, one critical reading, xenon high", head := atom "base_emergency_shutdown", body := [atom "recent_xenon_cc1"], neg := [atom "dead_zone", atom "cc2"] },
    { name := "line 124: temperature >= 640 and pressure >= 2450", head := atom "base_emergency_shutdown", body := [atom "combo"], neg := [atom "dead_zone", atom "cc2", atom "recent_xenon_cc1"] },
    { name := "line 128: one critical reading and all four high", head := atom "base_emergency_shutdown", body := [atom "cc1_hc4"], neg := [atom "dead_zone", atom "cc2", atom "recent_xenon_cc1", atom "combo"] },
    { name := "line 130: one critical reading", head := atom "base_hot_standby", body := [atom "cc1"], neg := [atom "dead_zone", atom "cc2", atom "recent_xenon_cc1", atom "combo", atom "cc1_hc4"] },
    { name := "line 130: three high readings", head := atom "base_hot_standby", body := [atom "hc3"], neg := [atom "dead_zone", atom "cc1"] },
    { name := "line 132: one or two high readings", head := atom "base_power_operation", body := [atom "hc1"], neg := [atom "dead_zone", atom "cc1", atom "hc3"] },
    { name := "line 135: nothing high", head := atom "base_shutdown", body := [], neg := [atom "dead_zone", atom "hc1"] } ]
  -- apply_operator_override (lines 148-224)
  ++ keep "ov_none" "line 149" ["shutdown", "hot_standby", "power_operation", "emergency_shutdown"]
  ++ keep "ov_suppress" "line 154" ["emergency_shutdown"]
  ++ ["hot_standby", "power_operation", "shutdown"].map (fun s =>
       { name := s!"line 156: SuppressAlarm turns {s} into Shutdown", head := atom "rec_shutdown", body := [atom s!"base_{s}", atom "ov_suppress"] })
  ++ keep "ov_delay" "line 169" ["emergency_shutdown"]
  ++ ["hot_standby", "power_operation", "shutdown"].map (fun s =>
       { name := s!"line 187: DelayScram, marginal, rods >= 70: {s} becomes PowerOperation", head := atom "rec_power_operation",
         body := [atom s!"base_{s}", atom "ov_delay", atom "marginal_rods"] })
  ++ ["hot_standby", "power_operation", "shutdown"].map (fun s =>
       { name := s!"line 189: DelayScram not applicable, {s} stays", head := atom s!"rec_{s}",
         body := [atom s!"base_{s}", atom "ov_delay"], neg := [atom "marginal_rods"] })
  ++ [{ name := "line 194: BypassInterlock turns HotStandby into PowerOperation", head := atom "rec_power_operation", body := [atom "base_hot_standby", atom "ov_bypass"] }]
  ++ keep "ov_bypass" "line 197/202" ["power_operation", "shutdown", "emergency_shutdown"]
  ++ keep "ov_maint" "line 207" ["emergency_shutdown"]
  ++ ["hot_standby", "power_operation", "shutdown"].map (fun s =>
       { name := s!"line 213/222: MaintenanceMode turns {s} into Shutdown", head := atom "rec_shutdown", body := [atom s!"base_{s}", atom "ov_maint"] })
  -- should_initiate_scram (lines 234-253)
  ++ [ { name := "line 236: EmergencyShutdown, safety system operational", head := atom "scram", body := [atom "rec_emergency_shutdown", atom "sys_operational"], neg := [atom "dead_zone"] },
       { name := "line 238: EmergencyShutdown, safety system degraded", head := atom "scram", body := [atom "rec_emergency_shutdown", atom "sys_degraded"], neg := [atom "dead_zone"] },
       { name := "line 245: HotStandby, safety system degraded", head := atom "scram", body := [atom "rec_hot_standby", atom "sys_degraded"], neg := [atom "dead_zone"] },
       { name := "line 249: PowerOperation, operational, SCRAM < 6 h ago and xenon >= 25", head := atom "scram", body := [atom "rec_power_operation", atom "sys_operational", atom "scram6_xenon_high"], neg := [atom "dead_zone"] },
       { name := "line 251: PowerOperation, degraded, SCRAM < 12 h ago", head := atom "scram", body := [atom "rec_power_operation", atom "sys_degraded", atom "time_lt_12"], neg := [atom "dead_zone"] },
  -- should_activate_eccs (lines 260-268)
       { name := "line 261: EmergencyShutdown and temperature >= 620", head := atom "eccs", body := [atom "rec_emergency_shutdown", atom "temp_ge_620"], neg := [atom "dead_zone"] },
       { name := "line 265: HotStandby, xenon high, temperature >= 620", head := atom "eccs", body := [atom "rec_hot_standby", atom "xenon_high", atom "temp_ge_620"], neg := [atom "dead_zone"] },
       { name := "line 267: HotStandby, xenon not high, temperature >= 650", head := atom "eccs", body := [atom "rec_hot_standby", atom "temp_critical"], neg := [atom "dead_zone", atom "xenon_high"] },
  -- should_isolate_containment (lines 278-282)
       { name := "line 278: EmergencyShutdown, radiation >= 80, pressure >= 1500", head := atom "isolate", body := [atom "rec_emergency_shutdown", atom "rad_high", atom "pres_ge_1500"], neg := [atom "dead_zone"] } ]

def templates : Templates := [
  ("dz_both", "temperature is 618-622 and pressure is 2390-2410"),
  ("dz_xenon", "xenon is over 30, temperature is 618-622 and pressure is 2400 or more"),
  ("dead_zone", "the reading is in the measurement dead zone"),
  ("cc2", "two or more of temperature >= 650, pressure >= 2500, flux >= 105, radiation >= 100"),
  ("recent_xenon_cc1", "last SCRAM under 12 h ago, one critical reading, xenon >= 25"),
  ("combo", "temperature >= 640 and pressure >= 2450"),
  ("cc1_hc4", "one critical reading and all four high readings (temp >= 620, pressure >= 2400, flux >= 103, radiation >= 80)"),
  ("cc1", "at least one critical reading"), ("hc3", "three or more high readings"), ("hc1", "at least one high reading"),
  ("ov_none", "no override"), ("ov_suppress", "operator override SuppressAlarm"), ("ov_delay", "operator override DelayScram"),
  ("ov_bypass", "operator override BypassInterlock"), ("ov_maint", "operator override MaintenanceMode"),
  ("marginal_rods", "temperature < 650, pressure < 2500 and rods >= 70% inserted"),
  ("sys_operational", "safety system is Operational"), ("sys_degraded", "safety system is Degraded"), ("sys_failed", "safety system is Failed"),
  ("cur_shutdown", "current state is Shutdown"), ("cur_hot_standby", "current state is HotStandby"),
  ("cur_power_operation", "current state is PowerOperation"), ("cur_emergency_shutdown", "current state is EmergencyShutdown"),
  ("scram6_xenon_high", "last SCRAM under 6 h ago and xenon >= 25"), ("time_lt_12", "last SCRAM under 12 h ago"),
  ("temp_ge_620", "temperature >= 620"), ("temp_critical", "temperature >= 650"), ("xenon_high", "xenon >= 25"),
  ("rad_high", "radiation >= 80"), ("pres_ge_1500", "pressure >= 1500"),
  ("base_shutdown", "severity classified as Shutdown"), ("base_hot_standby", "severity classified as HotStandby"),
  ("base_power_operation", "severity classified as PowerOperation"), ("base_emergency_shutdown", "severity classified as EmergencyShutdown"),
  ("rec_shutdown", "recommended state is Shutdown"), ("rec_hot_standby", "recommended state is HotStandby"),
  ("rec_power_operation", "recommended state is PowerOperation"), ("rec_emergency_shutdown", "recommended state is EmergencyShutdown"),
  ("scram", "SCRAM is initiated"), ("eccs", "ECCS is activated"), ("isolate", "containment is isolated"),
  ("response_invalid", "the response is marked invalid (dead zone)")]

def decisionPreds : List String :=
  ["rec_shutdown", "rec_hot_standby", "rec_power_operation", "rec_emergency_shutdown",
   "scram", "eccs", "isolate", "response_invalid"]

def model : SpecModel := ⟨encode, rules, templates, decisionPreds⟩

/-! ## The same function, written directly -/

structure Out where
  state : St
  scram : Bool
  eccs : Bool
  isolate : Bool
  valid : Bool
deriving Repr, DecidableEq

def classify (i : Input) : St :=
  if critCount i ≥ 2 then .emergencyShutdown
  else if recentXenonCc1 i then .emergencyShutdown
  else if combo i then .emergencyShutdown
  else if critCount i ≥ 1 && highCount i ≥ 4 then .emergencyShutdown
  else if critCount i ≥ 1 || highCount i ≥ 3 then .hotStandby
  else if highCount i ≥ 1 then .powerOperation
  else .shutdown

def override (base : St) (i : Input) : St :=
  match i.ov with
  | .noOverride => base
  | .suppressAlarm => if base = .emergencyShutdown then base else .shutdown
  | .delayScram =>
    if base = .emergencyShutdown then base
    else if marginalRods i then .powerOperation
    else base
  | .bypassInterlock => if base = .hotStandby then .powerOperation else base
  | .maintenanceMode => if base = .emergencyShutdown then base else .shutdown

def scramOf (s : St) (i : Input) : Bool :=
  match s, i.sys with
  | .emergencyShutdown, .operational => true
  | .emergencyShutdown, .degraded => true
  | .emergencyShutdown, .failed => false
  | .hotStandby, .operational => false
  | .hotStandby, .degraded => true
  | .hotStandby, .failed => false
  | .powerOperation, .operational => i.time < 12 && i.xenon ≥ 50
  | .powerOperation, .degraded => i.time < 24
  | .powerOperation, .failed => false
  | .shutdown, _ => false

def eccsOf (s : St) (i : Input) : Bool :=
  match s with
  | .emergencyShutdown => i.temp ≥ 1240
  | .hotStandby => if i.xenon ≥ 50 then i.temp ≥ 1240 else i.temp ≥ 1300
  | _ => false

def isolateOf (s : St) (i : Input) : Bool := s == .emergencyShutdown && i.rad ≥ 160 && i.pres ≥ 3000

def direct (i : Input) : Out :=
  if deadBoth i || deadXenon i then ⟨i.cur, false, false, false, false⟩
  else
    let s := override (classify i) i
    ⟨s, scramOf s i, eccsOf s i, isolateOf s i, true⟩

/-! ## Properties -/

/-- Scram requires the safety system to be able to act, except for the degraded-only and
power-operation cases; in particular a FAILED system never scrams. -/
theorem failed_never_scrams (i : Input) (h : i.sys = .failed) : (direct i).scram = false := by
  unfold direct scramOf
  split <;> simp_all <;> split <;> simp_all

/-! ### Q3: "critical temperature (≥ 650 °C) with an Operational safety system always SCRAMs" -/

/-- A witness against the property: 650 °C alone, nothing else abnormal, no override. -/
def witness : Input :=
  { temp := 1300, pres := 3000, flux := 200, rad := 100, rods := 160, xenon := 20, time := 200,
    sys := .operational, ov := .noOverride, cur := .powerOperation }

/-- The property as stated is FALSE. -/
theorem property_violated :
    ¬ (∀ i : Input, i.temp ≥ 1300 → i.sys = .operational → (direct i).scram = true) := by
  intro h
  have := h witness (by decide) (by decide)
  revert this
  decide

/-- A critical temperature is never in the dead zone: the reading is always valid. -/
theorem crit_temp_valid (i : Input) (h : i.temp ≥ 1300) : (direct i).valid = true := by
  have hv : ¬ (deadBoth i || deadXenon i) := by
    simp only [deadBoth, deadXenon]; simp; omega
  simp [direct, hv]

/-- Overrides never remove or add EmergencyShutdown: on a valid reading the final state is
EmergencyShutdown exactly when classify_severity says so. -/
theorem override_preserves_es (i : Input) (hv : ¬ (deadBoth i || deadXenon i)) :
    (direct i).state = .emergencyShutdown ↔ classify i = .emergencyShutdown := by
  simp only [direct, hv, ite_false]
  cases hc : classify i <;> cases h : i.ov <;>
    simp [override, hc, h] <;> split <;> simp

/-- The exact condition under which classify_severity says EmergencyShutdown when temperature is critical. -/
def esCond (i : Input) : Prop :=
  i.pres ≥ 4900 ∨ i.flux ≥ 210 ∨ i.rad ≥ 200 ∨ (i.time < 24 ∧ i.xenon ≥ 50) ∨
  (i.pres ≥ 4800 ∧ i.flux ≥ 206 ∧ i.rad ≥ 160)

set_option maxHeartbeats 4000000 in
theorem classify_crit (i : Input) (hT : i.temp ≥ 1300) :
    (classify i = .emergencyShutdown ∧ esCond i) ∨ (classify i = .hotStandby ∧ ¬ esCond i) := by
  simp only [classify, esCond, critCount, highCount, recentXenonCc1, combo, b]
  repeat' split
  all_goals simp_all
  all_goals omega

/-- Exact condition for a SCRAM when the temperature is critical and the safety system is Operational. It does
not depend on the operator override, the current state or the rods. -/
theorem crit_temp_scram_iff (i : Input) (hT : i.temp ≥ 1300) (hs : i.sys = .operational) :
    (direct i).scram = true ↔ esCond i := by
  have hv : ¬ (deadBoth i || deadXenon i) := by
    simp only [deadBoth, deadXenon]; simp; omega
  have hm : marginalRods i = false := by simp [marginalRods]; omega
  simp only [direct, hv, scramOf, hs]
  rcases classify_crit i hT with ⟨hc, hx⟩ | ⟨hc, hx⟩ <;> cases h : i.ov <;>
    simp [override, hc, h, hm, hx]
  all_goals (simp only [esCond, not_or, not_and] at hx; rcases hx with ⟨h1, h2, h3, h4, h5⟩; by_cases h24 : i.time < 24 <;> simp_all <;> omega)

/-! ### Q2: when does the system SCRAM? -/

/-- A SCRAM needs a valid reading and one of three final states; the safety-system status gates each. -/
theorem scram_iff (i : Input) :
    (direct i).scram = true ↔
      ¬ (deadBoth i || deadXenon i) = true ∧
      ((override (classify i) i = .emergencyShutdown ∧ i.sys ≠ .failed) ∨
       (override (classify i) i = .hotStandby ∧ i.sys = .degraded) ∨
       (override (classify i) i = .powerOperation ∧
         ((i.sys = .operational ∧ i.time < 12 ∧ i.xenon ≥ 50) ∨ (i.sys = .degraded ∧ i.time < 24)))) := by
  by_cases hv : (deadBoth i || deadXenon i) = true
  · simp [direct, hv]
  · simp only [direct, hv, scramOf]
    cases h : override (classify i) i <;> cases hs : i.sys <;> simp [hv]

/-- A Failed safety system never SCRAMs. -/
theorem failed_no_scram (i : Input) (h : i.sys = .failed) : (direct i).scram = false := by
  have := scram_iff i
  cases hh : (direct i).scram <;> simp_all

/-- No override ever changes whether the final state is EmergencyShutdown (see `override_preserves_es`);
so an override can only matter for scram through HotStandby/PowerOperation. -/
theorem override_never_creates_es (i : Input) (hv : ¬ (deadBoth i || deadXenon i)) :
    classify i ≠ .emergencyShutdown → (direct i).state ≠ .emergencyShutdown := by
  intro h hh; exact h ((override_preserves_es i hv).1 hh)

/-- The dead zone suppresses everything, even with two critical readings and an Operational system. -/
theorem dead_zone_no_scram (i : Input) (h : (deadBoth i || deadXenon i) = true) :
    (direct i).scram = false ∧ (direct i).valid = false := by simp [direct, h]

def deadWitness : Input :=
  { temp := 1240, pres := 5000, flux := 210, rad := 100, rods := 160, xenon := 62, time := 200,
    sys := .operational, ov := .noOverride, cur := .powerOperation }

theorem dead_zone_hides_two_criticals :
    critCount deadWitness ≥ 2 ∧ deadWitness.sys = .operational ∧ (direct deadWitness).scram = false := by decide

/-- The second dead-zone disjunct is reachable (not shadowed by the first): pressure above 2410. -/
theorem dead_xenon_not_shadowed : ∃ i, deadXenon i = true ∧ deadBoth i = false :=
  ⟨deadWitness, by decide, by decide⟩

/-- The `critical ≥ 1 and high = 4` branch (line 128) is reachable: it is the only branch that fires here. -/
def line128Witness : Input :=
  { temp := 1300, pres := 4810, flux := 206, rad := 160, rods := 100, xenon := 20, time := 200,
    sys := .operational, ov := .noOverride, cur := .shutdown }

theorem line128_reachable :
    critCount line128Witness = 1 ∧ ¬ recentXenonCc1 line128Witness = true ∧ ¬ combo line128Witness = true ∧
    classify line128Witness = .emergencyShutdown := by decide
