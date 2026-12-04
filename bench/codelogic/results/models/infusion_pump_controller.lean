import SpecKit

/-!
# infusion_pump_controller: determine_infusion_safety as rules

Models `determine_infusion_safety` in ../model.py. Inputs are the drug class
(`Opioid`/`Vasopressor`/`Fluid`), patient risk (`LowRisk`/`MediumRisk`/
`HighRisk`), weight, hardware (`Normal`/`Degraded`/`Critical`), requested
rate and battery level. Decisions: `allow`, `invalid` (configuration rejected),
`double_check`, `alarm`, and `max_rate N` (the adjusted maximum rate).
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Drug | opioid | vasopressor | fluid deriving DecidableEq, Repr, Inhabited
inductive Risk | low | medium | high deriving DecidableEq, Repr, Inhabited
inductive Hw | normal | degraded | critical deriving DecidableEq, Repr, Inhabited

structure Input where
  drug : Drug
  risk : Risk
  weight : Int
  hw : Hw
  rate : Int
  battery : Int
deriving Repr, Inhabited

def Drug.name : Drug → String | .opioid => "Opioid" | .vasopressor => "Vasopressor" | .fluid => "Fluid"
def Risk.name : Risk → String | .low => "LowRisk" | .medium => "MediumRisk" | .high => "HighRisk"
def Hw.name : Hw → String | .normal => "Normal" | .degraded => "Degraded" | .critical => "Critical"

def parseDrug : String → Except String Drug
  | "Opioid" => pure .opioid | "Vasopressor" => pure .vasopressor | "Fluid" => pure .fluid
  | s => throw s!"unknown drug {s}"
def parseRisk : String → Except String Risk
  | "LowRisk" => pure .low | "MediumRisk" => pure .medium | "HighRisk" => pure .high
  | s => throw s!"unknown risk {s}"
def parseHw : String → Except String Hw
  | "Normal" => pure .normal | "Degraded" => pure .degraded | "Critical" => pure .critical
  | s => throw s!"unknown hardware {s}"

def Input.ofJson (j : Json) : Except String Input := do
  pure { drug := ← parseDrug (← getStr j "drug"), risk := ← parseRisk (← getStr j "risk"),
         weight := ← getInt j "weight", hw := ← parseHw (← getStr j "hardware"),
         rate := ← getInt j "rate", battery := ← getInt j "battery" }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("drug", i.drug.name), ("risk", i.risk.name), ("weight", i.weight),
              ("hardware", i.hw.name), ("rate", i.rate), ("battery", i.battery)]

/-! The arithmetic of the code, as pure functions. -/

def isCritDrug : Drug → Bool | .opioid => true | .vasopressor => true | .fluid => false

def baseMax : Drug → Int | .opioid => 20 | .vasopressor => 30 | .fluid => 500
def baseMin : Drug → Int | .opioid => 1 | .vasopressor => 1 | .fluid => 10

def weightFactor (d : Drug) (w : Int) : Int :=
  match d with
  | .opioid => if w < 50 then 60 else if w > 90 then 120 else 100
  | .vasopressor => if w < 60 then 70 else if w > 85 then 110 else 100
  | .fluid => 100

def riskFactor : Risk → Int | .low => 100 | .medium => 80 | .high => 60

def maxRate (d : Drug) (r : Risk) (w : Int) : Int := (baseMax d * weightFactor d w * riskFactor r) / 10000

def deadZone (i : Input) : Bool :=
  decide (48 ≤ i.rate ∧ i.rate ≤ 52 ∧ 69 ≤ i.weight ∧ i.weight ≤ 71 ∧ 19 ≤ i.battery ∧ i.battery ≤ 21)

def valid (i : Input) : Bool :=
  !(deadZone i || decide (i.battery < 10) || decide (i.rate < 0 ∨ i.rate > 1000))

/-- The code's `max_rate` as seen in the returned decision (0 when invalid). -/
def shownMax (i : Input) : Int := if valid i then maxRate i.drug i.risk i.weight else 0

/-! Facts: every condition the code tests. -/

def facts (i : Input) : List Fact :=
  let mx := maxRate i.drug i.risk i.weight
  let mn := baseMin i.drug
  when (valid i) (fact "valid") ++
  when (!valid i) (fact "invalid") ++
  when (deadZone i) (fact "dead_zone") ++
  when (i.battery < 10) (fact "battery_low") ++
  when (i.rate < 0 || i.rate > 1000) (fact "rate_out_of_range") ++
  [fact "max_given" [toString (if valid i then mx else 0)]] ++
  when (isCritDrug i.drug) (fact "critical_drug") ++
  when (i.risk == .high) (fact "high_risk") ++
  when (i.hw == .normal) (fact "hw_normal") ++
  when (i.hw == .degraded) (fact "hw_degraded") ++
  when (i.hw == .critical) (fact "hw_critical") ++
  when (i.rate ≤ 50) (fact "rate_le_50") ++
  when (i.rate ≤ 10) (fact "rate_le_10") ++
  when (mn ≤ i.rate) (fact "rate_ge_min") ++
  when (i.rate ≤ mx) (fact "rate_le_max") ++
  when (i.rate > (mx * 80) / 100) (fact "rate_over_80pct") ++
  when (i.rate > mx) (fact "rate_over_max")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 'if not valid': configuration rejected", head := atom "invalid_out", body := [atom "invalid"] },
  { name := "max_rate shown", head := atom "max_rate" [v "N"], body := [atom "max_given" [v "N"]] },
  -- evaluate_hardware_safety
  { name := "hardware: Normal is ok", head := atom "hw_ok", body := [atom "hw_normal"] },
  { name := "hardware: Degraded with rate <= 50 is ok", head := atom "hw_ok", body := [atom "hw_degraded", atom "rate_le_50"] },
  { name := "hardware: Degraded override (critical drug, HighRisk) is ok", head := atom "hw_ok",
    body := [atom "hw_degraded", atom "critical_drug", atom "high_risk"] },
  { name := "hardware: Critical allows critical drug at rate <= 10", head := atom "hw_ok",
    body := [atom "hw_critical", atom "critical_drug", atom "rate_le_10"] },
  -- final_allowed
  { name := "final_allowed: hardware ok and rate in bounds", head := atom "allow",
    body := [atom "valid", atom "hw_ok", atom "rate_ge_min", atom "rate_le_max"] },
  -- needs_double_check
  { name := "double check: critical drug, HighRisk", head := atom "double_check",
    body := [atom "valid", atom "critical_drug", atom "high_risk"] },
  { name := "double check: critical drug, Degraded hardware", head := atom "double_check",
    body := [atom "valid", atom "critical_drug", atom "hw_degraded"] },
  { name := "double check: critical drug, rate over 80% of max", head := atom "double_check",
    body := [atom "valid", atom "critical_drug", atom "rate_over_80pct"] },
  -- check_alarm_conditions: 2 of 4 (c1 critical drug, c2 HighRisk, c3 Critical hw, c4 rate over max)
  { name := "alarm: c1 critical drug + c2 HighRisk", head := atom "alarm", body := [atom "valid", atom "critical_drug", atom "high_risk"] },
  { name := "alarm: c1 critical drug + c3 Critical hardware", head := atom "alarm", body := [atom "valid", atom "critical_drug", atom "hw_critical"] },
  { name := "alarm: c1 critical drug + c4 rate over max", head := atom "alarm", body := [atom "valid", atom "critical_drug", atom "rate_over_max"] },
  { name := "alarm: c2 HighRisk + c3 Critical hardware", head := atom "alarm", body := [atom "valid", atom "high_risk", atom "hw_critical"] },
  { name := "alarm: c2 HighRisk + c4 rate over max", head := atom "alarm", body := [atom "valid", atom "high_risk", atom "rate_over_max"] },
  { name := "alarm: c3 Critical hardware + c4 rate over max", head := atom "alarm", body := [atom "valid", atom "hw_critical", atom "rate_over_max"] }
]

def templates : Templates := [
  ("valid", "the configuration is valid"), ("invalid", "the configuration is invalid (dead zone, battery < 10, or rate outside 0..1000)"),
  ("dead_zone", "rate 48-52, weight 69-71 and battery 19-21 together (dead zone)"),
  ("battery_low", "battery is below 10"), ("rate_out_of_range", "rate is below 0 or above 1000"),
  ("max_given", "the adjusted maximum rate is $1"), ("max_rate", "the adjusted maximum rate reported is $1"),
  ("critical_drug", "the drug is Opioid or Vasopressor"), ("high_risk", "the patient is HighRisk"),
  ("hw_normal", "hardware is Normal"), ("hw_degraded", "hardware is Degraded"), ("hw_critical", "hardware is Critical"),
  ("rate_le_50", "rate is 50 or less"), ("rate_le_10", "rate is 10 or less"),
  ("rate_ge_min", "rate is at least the drug's minimum"), ("rate_le_max", "rate is at most the adjusted maximum"),
  ("rate_over_80pct", "rate is above 80% of the adjusted maximum"), ("rate_over_max", "rate is above the adjusted maximum"),
  ("hw_ok", "the hardware check passes"), ("allow", "infusion is allowed"), ("invalid_out", "infusion is rejected as an invalid configuration"),
  ("double_check", "a double check is required"), ("alarm", "the alarm is triggered")]

def model : SpecModel := { encode := encode, rules := rules, templates := templates, decisions := ["allow", "invalid_out", "double_check", "alarm", "max_rate"] }

/-- The same function, written directly: (allow, double_check, alarm, max_rate). -/
def direct : Input → Bool × Bool × Bool × Int
  | ⟨d, r, w, hw, q, b⟩ =>
  if !valid ⟨d, r, w, hw, q, b⟩ then (false, false, false, 0)
  else
    let mx := maxRate d r w
    let hwOk : Bool :=
      match hw with
      | .normal => true
      | .degraded => (isCritDrug d && r == .high) || decide (q ≤ 50)
      | .critical => isCritDrug d && decide (q ≤ 10)
    let inBounds := decide (baseMin d ≤ q) && decide (q ≤ mx)
    let dc := isCritDrug d && (r == .high || hw == .degraded || decide (q > (mx * 80) / 100))
    let n := (if isCritDrug d then 1 else 0) + (if r == .high then 1 else 0)
           + (if hw == .critical then 1 else 0) + (if q > mx then 1 else 0)
    (hwOk && inBounds, dc, decide (n ≥ 2), mx)

/-! ## Proofs -/

/-- The adjusted maximum of a critical drug is never below 7, whatever the weight and risk. -/
theorem maxRate_crit_ge_7 (d : Drug) (r : Risk) (w : Int) (h : isCritDrug d = true) :
    7 ≤ maxRate d r w := by
  cases d <;> cases r <;> simp [isCritDrug] at h <;> simp only [maxRate, weightFactor, baseMax, riskFactor] <;>
    (try split) <;> (try split) <;> omega

/-- ... and the configuration is invalid exactly in the three ways the code lists. -/
theorem invalid_iff (i : Input) :
    valid i = false ↔
      ((48 ≤ i.rate ∧ i.rate ≤ 52 ∧ 69 ≤ i.weight ∧ i.weight ≤ 71 ∧ 19 ≤ i.battery ∧ i.battery ≤ 21)
        ∨ i.battery < 10 ∨ i.rate < 0 ∨ i.rate > 1000) := by
  simp [valid, deadZone]
  omega

theorem valid_iff (i : Input) :
    valid i = true ↔
      ¬((48 ≤ i.rate ∧ i.rate ≤ 52 ∧ 69 ≤ i.weight ∧ i.weight ≤ 71 ∧ 19 ≤ i.battery ∧ i.battery ≤ 21)
        ∨ i.battery < 10 ∨ i.rate < 0 ∨ i.rate > 1000) := by
  simp [valid, deadZone]
  omega

/-- Q2: with Critical hardware, infusion is allowed exactly when the drug is Opioid or
Vasopressor, battery >= 10, and 1 <= rate <= min(10, adjusted max). -/
theorem critical_allow_iff (i : Input) (h : i.hw = .critical) :
    (direct i).1 = true ↔
      (isCritDrug i.drug = true ∧ 10 ≤ i.battery ∧ 1 ≤ i.rate ∧ i.rate ≤ 10 ∧
        i.rate ≤ maxRate i.drug i.risk i.weight) := by
  obtain ⟨d, r, w, hw, q, b⟩ := i
  simp only at h
  subst h
  have hvi := valid_iff ⟨d, r, w, .critical, q, b⟩
  dsimp only at hvi
  by_cases hv : valid ⟨d, r, w, .critical, q, b⟩ = true
  · have h1 := hvi.1 hv
    unfold direct
    simp only [hv, Bool.not_true, ite_false, Bool.false_eq_true]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    cases d <;> simp [isCritDrug, baseMin] <;> omega
  · have hv' : valid ⟨d, r, w, .critical, q, b⟩ = false := by simpa using hv
    have h2 : ¬ valid ⟨d, r, w, .critical, q, b⟩ = true := hv
    have h3 := fun h => h2 (hvi.2 h)
    unfold direct
    simp only [hv', Bool.not_false, ite_true]
    constructor
    · intro hh; simp at hh
    · intro ⟨_, hb, hq1, hq2, _⟩
      exact absurd (by omega) h3

/-- For a Fluid, Critical hardware never allows. -/
theorem fluid_critical_never (i : Input) (h : i.hw = .critical) (hd : i.drug = .fluid) :
    (direct i).1 = false := by
  obtain ⟨d, r, w, hw, q, b⟩ := i
  simp only at h hd
  subst h hd
  simp only [direct, isCritDrug]
  split <;> simp

/-- Q3: a HighRisk patient on a critical drug needs a double check exactly when the
configuration is valid. -/
theorem highrisk_crit_double_check_iff (i : Input) (hr : i.risk = .high) (hc : isCritDrug i.drug = true) :
    (direct i).2.1 = true ↔ valid i = true := by
  obtain ⟨d, r, w, hw, q, b⟩ := i
  subst hr
  unfold direct
  by_cases hv : valid ⟨d, .high, w, hw, q, b⟩ = true <;> simp [hv, hc]

/-- Edge case, witnessed: HighRisk Opioid, rate 50, weight 70, battery 20 is in the dead zone;
no double check, no alarm, no infusion. -/
theorem dead_zone_witness :
    direct ⟨.opioid, .high, 70, .normal, 50, 20⟩ = (false, false, false, 0) := by decide

/-- Witness for Q2: Critical hardware allows an Opioid at rate 10 (heavy, LowRisk, max 24). -/
theorem critical_allow_witness :
    (direct ⟨.opioid, .low, 95, .critical, 10, 50⟩).1 = true := by decide

/-- Witness: lightweight HighRisk Opioid has max 7, so rate 8 is refused although Critical hardware accepts <= 10. -/
theorem critical_light_high_opioid_cap :
    (direct ⟨.opioid, .high, 40, .critical, 8, 50⟩).1 = false ∧ (direct ⟨.opioid, .high, 40, .critical, 7, 50⟩).1 = true := by decide
