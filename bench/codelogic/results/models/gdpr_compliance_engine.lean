import SpecKit

/-!
# GDPR compliance engine as rules

Models `determine_gdpr_compliance` from `../model.py`. Line references are to
that file's function bodies (see comments on each rule).
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Cat | personal | sensitive | health deriving Repr, DecidableEq, Inhabited
inductive Basis | consent | legal | legit deriving Repr, DecidableEq, Inhabited
inductive Qual | explicit | implicit | withdrawn deriving Repr, DecidableEq, Inhabited
inductive Dest | eu | third deriving Repr, DecidableEq, Inhabited
inductive Risk | low | medium | high | critical deriving Repr, DecidableEq, Inhabited

def Cat.ofStr : String → Except String Cat
  | "Personal" => pure .personal | "Sensitive" => pure .sensitive | "Health" => pure .health
  | s => throw s!"bad data_cat {s}"
def Basis.ofStr : String → Except String Basis
  | "Consent" => pure .consent | "LegalObligation" => pure .legal | "LegitimateInterests" => pure .legit
  | s => throw s!"bad lawful_basis {s}"
def Qual.ofStr : String → Except String Qual
  | "Explicit" => pure .explicit | "Implicit" => pure .implicit | "Withdrawn" => pure .withdrawn
  | s => throw s!"bad consent_quality {s}"
def Dest.ofStr : String → Except String Dest
  | "EUCountry" => pure .eu | "ThirdCountry" => pure .third
  | s => throw s!"bad destination {s}"

def Cat.str : Cat → String | .personal => "Personal" | .sensitive => "Sensitive" | .health => "Health"
def Basis.str : Basis → String | .consent => "Consent" | .legal => "LegalObligation" | .legit => "LegitimateInterests"
def Qual.str : Qual → String | .explicit => "Explicit" | .implicit => "Implicit" | .withdrawn => "Withdrawn"
def Dest.str : Dest → String | .eu => "EUCountry" | .third => "ThirdCountry"

structure Input where
  cat : Cat
  basis : Basis
  qual : Qual
  age : Int
  auto : Bool
  prof : Bool
  dest : Dest
  score : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { cat := ← Cat.ofStr (← getStr j "data_cat"), basis := ← Basis.ofStr (← getStr j "lawful_basis"),
         qual := ← Qual.ofStr (← getStr j "consent_quality"), age := ← getInt j "consent_age",
         auto := ← getBool j "automated_decision", prof := ← getBool j "profiling",
         dest := ← Dest.ofStr (← getStr j "destination"), score := ← getInt j "transfer_safeguard_score" }

def Input.toJson (i : Input) : Json := Json.mkObj [("data_cat", i.cat.str), ("lawful_basis", i.basis.str),
  ("consent_quality", i.qual.str), ("consent_age", i.age), ("automated_decision", i.auto),
  ("profiling", i.prof), ("destination", i.dest.str), ("transfer_safeguard_score", i.score)]

def Input.explicitCat (i : Input) : Bool := i.cat != .personal
def Input.deadZone (i : Input) : Bool := 58 ≤ i.score && i.score ≤ 62 && 23 ≤ i.age && i.age ≤ 25
def Input.extreme (i : Input) : Bool := i.score < 0 || i.score > 100
def Input.invalid (i : Input) : Bool := i.deadZone || i.extreme
def Input.third (i : Input) : Bool := i.dest == .third
def Input.riskCount (i : Input) : Nat :=
  (if i.explicitCat then 1 else 0) + (if i.auto then 1 else 0) + (if i.prof then 1 else 0) + (if i.third then 1 else 0)

def facts (i : Input) : List Fact :=
  when i.deadZone (fact "dead_zone") ++
  when i.extreme (fact "extreme_score") ++
  when i.invalid (fact "invalid_input") ++
  when (i.cat == .personal) (fact "cat_personal") ++
  when (i.cat == .sensitive) (fact "cat_sensitive") ++
  when (i.cat == .health) (fact "cat_health") ++
  when i.explicitCat (fact "explicit_cat") ++
  when (i.basis == .consent) (fact "basis_consent") ++
  when (i.basis == .legal) (fact "basis_legal") ++
  when (i.basis == .legit) (fact "basis_legit") ++
  when (i.qual == .explicit) (fact "q_explicit") ++
  when (i.qual == .implicit) (fact "q_implicit") ++
  when (i.qual == .withdrawn) (fact "q_withdrawn") ++
  when (i.age ≤ 24) (fact "age_valid") ++
  when i.auto (fact "automated") ++
  when i.prof (fact "profiling") ++
  when (i.explicitCat && i.auto) (fact "sensitive_automated") ++
  when (i.dest == .eu) (fact "dest_eu") ++
  when i.third (fact "dest_third") ++
  when (i.score ≥ 60) (fact "score_ge60") ++
  when (i.score ≥ 80) (fact "score_ge80") ++
  when (i.score ≥ 90) (fact "score_ge90") ++
  when (i.riskCount ≥ 2) (fact "risk_ge2") ++
  when (i.riskCount ≥ 3) (fact "risk_ge3") ++
  when (i.riskCount ≥ 4) (fact "risk_ge4")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  -- _evaluate_lawful_basis
  { name := "basis: LegalObligation allows (override), no sensitive+automated exception",
    head := atom "basis_ok", body := [atom "basis_legal"], neg := [atom "sensitive_automated", atom "invalid_input"] },
  { name := "basis: explicit consent, age <= 24",
    head := atom "consent_ok", body := [atom "q_explicit", atom "age_valid"], neg := [atom "invalid_input"] },
  { name := "basis: implicit consent, non-explicit category, age <= 24",
    head := atom "consent_ok", body := [atom "q_implicit", atom "age_valid"], neg := [atom "explicit_cat", atom "invalid_input"] },
  { name := "basis: Consent basis needs consent that meets requirements",
    head := atom "basis_ok", body := [atom "basis_consent", atom "consent_ok"] },
  { name := "basis: LegitimateInterests only for Personal data",
    head := atom "basis_ok", body := [atom "basis_legit"], neg := [atom "explicit_cat", atom "invalid_input"] },
  -- _check_transfer_compliance
  { name := "transfer: EU destination always compliant",
    head := atom "transfer_ok", body := [atom "dest_eu"], neg := [atom "invalid_input"] },
  { name := "transfer: third country, Personal, score >= 60",
    head := atom "transfer_ok", body := [atom "dest_third", atom "cat_personal", atom "score_ge60"], neg := [atom "invalid_input"] },
  { name := "transfer: third country, Sensitive, score >= 80",
    head := atom "transfer_ok", body := [atom "dest_third", atom "cat_sensitive", atom "score_ge80"], neg := [atom "invalid_input"] },
  { name := "transfer: third country, Health, score >= 90",
    head := atom "transfer_ok", body := [atom "dest_third", atom "cat_health", atom "score_ge90"], neg := [atom "invalid_input"] },
  -- _assess_risk
  { name := "risk: 4 factors is Critical", head := atom "risk_critical", body := [atom "risk_ge4"], neg := [atom "invalid_input"] },
  { name := "risk: 3 factors is High", head := atom "risk_high", body := [atom "risk_ge3"], neg := [atom "risk_ge4", atom "invalid_input"] },
  { name := "risk: 2 factors is Medium", head := atom "risk_medium", body := [atom "risk_ge2"], neg := [atom "risk_ge3", atom "invalid_input"] },
  { name := "risk: fewer than 2 factors is Low", head := atom "risk_low", body := [], neg := [atom "risk_ge2", atom "invalid_input"] },
  -- determine_gdpr_compliance
  { name := "main: invalid input rejects everything, risk Low", head := atom "risk_low", body := [atom "invalid_input"] },
  { name := "main: allowed = basis ok and transfer ok", head := atom "allowed", body := [atom "basis_ok", atom "transfer_ok"] },
  { name := "main: High risk needs PIA", head := atom "pia", body := [atom "risk_high"] },
  { name := "main: Critical risk needs PIA", head := atom "pia", body := [atom "risk_critical"] },
  { name := "main: Critical risk needs DPO review", head := atom "dpo", body := [atom "risk_critical"] }
]

def templates : Templates := [
  ("dead_zone", "score 58-62 with consent age 23-25"), ("extreme_score", "score outside 0-100"),
  ("invalid_input", "the input is rejected as invalid"), ("cat_personal", "data is Personal"),
  ("cat_sensitive", "data is Sensitive"), ("cat_health", "data is Health"),
  ("explicit_cat", "data is Sensitive or Health"), ("basis_consent", "basis is Consent"),
  ("basis_legal", "basis is LegalObligation"), ("basis_legit", "basis is LegitimateInterests"),
  ("q_explicit", "consent is Explicit"), ("q_implicit", "consent is Implicit"), ("q_withdrawn", "consent is Withdrawn"),
  ("age_valid", "consent age is at most 24 months"), ("automated", "automated decision-making"),
  ("profiling", "profiling"), ("sensitive_automated", "sensitive/health data with automated decision"),
  ("dest_eu", "destination is EU"), ("dest_third", "destination is a third country"),
  ("score_ge60", "score >= 60"), ("score_ge80", "score >= 80"), ("score_ge90", "score >= 90"),
  ("risk_ge2", "at least 2 risk factors"), ("risk_ge3", "at least 3 risk factors"), ("risk_ge4", "all 4 risk factors"),
  ("basis_ok", "the lawful basis is sufficient"), ("consent_ok", "consent meets requirements"),
  ("transfer_ok", "the transfer is allowed"), ("allowed", "processing is allowed"),
  ("pia", "a PIA is required"), ("dpo", "DPO review is required"),
  ("risk_low", "risk is Low"), ("risk_medium", "risk is Medium"), ("risk_high", "risk is High"),
  ("risk_critical", "risk is Critical")]

def model : SpecModel := { encode := encode, rules := rules, templates := templates, decisions := ["allowed", "pia", "dpo", "consent_ok", "transfer_ok", "risk_low", "risk_medium", "risk_high", "risk_critical"] }

structure Out where
  allowed : Bool
  pia : Bool
  dpo : Bool
  consent : Bool
  transfer : Bool
  risk : Risk
deriving Repr, DecidableEq

def consentOk (i : Input) : Bool :=
  match i.qual with
  | .withdrawn => false
  | .implicit => !i.explicitCat && decide (i.age ≤ 24)
  | .explicit => decide (i.age ≤ 24)

def basisOk (i : Input) : Bool :=
  match i.basis with
  | .legal => !(i.explicitCat && i.auto)
  | .consent => consentOk i
  | .legit => !i.explicitCat

def transferOk (i : Input) : Bool :=
  match i.dest with
  | .eu => true
  | .third => match i.cat with
    | .personal => decide (i.score ≥ 60)
    | .sensitive => decide (i.score ≥ 80)
    | .health => decide (i.score ≥ 90)

def riskOf (i : Input) : Risk :=
  if i.riskCount ≥ 4 then .critical else if i.riskCount ≥ 3 then .high
  else if i.riskCount ≥ 2 then .medium else .low

/-- The same function, written directly, to check the rules against. -/
def direct (i : Input) : Out :=
  if i.invalid then ⟨false, false, false, false, false, .low⟩
  else
    let r := riskOf i
    ⟨basisOk i && transferOk i, r == .high || r == .critical, r == .critical, consentOk i, transferOk i, r⟩

/-- Safety property: Critical risk always requires DPO review. -/
theorem critical_requires_dpo (i : Input) : (direct i).risk = .critical → (direct i).dpo = true := by
  unfold direct
  split <;> simp_all

/-- Converse, to see exactly when DPO review is set. -/
theorem dpo_iff_critical (i : Input) : (direct i).dpo = true ↔ (direct i).risk = .critical := by
  unfold direct
  split <;> simp_all

/-- LegalObligation is rejected only if invalid, or sensitive/health + automated, or the transfer fails. -/
theorem legal_rejected_iff (i : Input) (h : i.basis = .legal) :
    (direct i).allowed = false ↔
      (i.invalid = true ∨ (i.explicitCat = true ∧ i.auto = true) ∨ transferOk i = false) := by
  unfold direct basisOk
  rw [h]
  by_cases hi : i.invalid = true
  · simp [hi]
  · simp only [hi, Bool.false_eq_true, ite_false]
    cases hc : i.explicitCat <;> cases ha : i.auto <;> cases ht : transferOk i <;> simp

/-- Edge case: four risk factors present, yet no DPO review, exactly when the input is rejected
(dead zone or score outside 0-100). The reported risk is then Low, so the property above still holds. -/
theorem four_factors_no_dpo_iff_invalid (i : Input) (h : 4 ≤ i.riskCount) :
    (direct i).dpo = false ↔ i.invalid = true := by
  unfold direct
  by_cases hi : i.invalid = true
  · simp [hi]
  · simp [hi, riskOf, h]

/-- When the input is valid, DPO review is required exactly when all four factors are present. -/
theorem riskCount_le_four (i : Input) : i.riskCount ≤ 4 := by
  unfold Input.riskCount; split <;> split <;> split <;> split <;> omega

theorem valid_dpo_iff_four (i : Input) (h : i.invalid = false) :
    (direct i).dpo = true ↔ 4 ≤ i.riskCount := by
  unfold direct
  have := riskCount_le_four i
  simp [h, riskOf]
  generalize i.riskCount = n at this ⊢
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
