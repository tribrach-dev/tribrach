import SpecKit

/-!
# automated_loan_approval_system: `determine_loan_approval` as rules

Each `return` in the Python is a rule (or a few, one per reason), named after
the branch.  `encode` computes every condition the code tests as a given fact.
`has_bankruptcy = False` and `monthly_income = 5000` are hardcoded in the code,
so they are constants here too.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  loanType : String      -- personal | auto | mortgage | business
  amount : Int
  credit : Int
  dti : Int
  age : Int
  employment : String    -- employed | self_employed | unemployed
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  let lt ← getStr j "loan_type"
  let em ← getStr j "employment_status"
  unless ["personal", "auto", "mortgage", "business"].contains lt do throw s!"bad loan_type {lt}"
  unless ["employed", "self_employed", "unemployed"].contains em do throw s!"bad employment_status {em}"
  pure { loanType := lt, amount := ← getInt j "loan_amount", credit := ← getInt j "credit_score",
         dti := ← getInt j "debt_to_income", age := ← getInt j "age", employment := em }

def Input.toJson (i : Input) : Json := Json.mkObj [("loan_type", i.loanType), ("loan_amount", i.amount),
  ("credit_score", i.credit), ("debt_to_income", i.dti), ("age", i.age), ("employment_status", i.employment)]

/-! ## The helper functions, as written in the Python -/

def riskScore (i : Input) : Int :=
  (max 0 (800 - i.credit)) / 10 + (max 0 (i.dti - 30)) / 2 +
    (if i.employment == "unemployed" then 50 else if i.employment == "self_employed" then 20 else 0)

def riskLevel (r : Int) : Nat := if r ≤ 20 then 0 else if r ≤ 40 then 1 else if r ≤ 70 then 2 else 3

def deadZone (i : Input) : Bool :=
  580 ≤ i.credit && i.credit ≤ 620 && 43 ≤ i.dti && i.dti ≤ 47 && 72 ≤ i.age && i.age ≤ 74

def badData (i : Input) : Bool :=
  i.credit < 300 || i.credit > 850 || i.dti < 0 || i.dti > 100 || i.age < 18 || i.age > 120

def typeLimit (t : String) : Int :=
  if t == "personal" then 100000 else if t == "auto" then 150000 else if t == "mortgage" then 2000000 else 1000000

def monthlyIncome : Int := 5000

def rate (i : Input) (lvl : Nat) : Int :=
  let grade : Int := if i.credit ≥ 750 then 0 else if i.credit ≥ 700 then 100 else if i.credit ≥ 650 then 250 else 500
  let ty : Int := if i.loanType == "mortgage" then 0 else if i.loanType == "auto" then 50
    else if i.loanType == "personal" then 300 else 200
  min 3600 (max 300 (300 + grade + ty + (lvl : Int) * 50))

/-! ## Facts: every condition the code tests -/

def facts (i : Input) : List Fact :=
  let r := riskScore i
  let lvl := riskLevel r
  let invalid := deadZone i || badData i
  let manual := lvl ≥ 3 || i.amount > 500000 || i.dti > 45
  let meets := 18 ≤ i.age && i.age ≤ 75 && i.credit ≥ 500 && monthlyIncome ≥ 2000 && i.dti ≤ 50 &&
    i.amount > 0 && i.amount ≤ typeLimit i.loanType
  when (deadZone i) (fact "dead_zone") ++
  when (badData i) (fact "bad_data") ++
  when invalid (fact "invalid") ++
  when (lvl ≥ 3) (fact "extreme_risk") ++
  when (i.amount > 500000) (fact "big_loan") ++
  when (i.dti > 45) (fact "dti_over_45") ++
  when manual (fact "manual") ++
  when (i.age > 75) (fact "age_over_75") ++
  when (i.credit < 500) (fact "credit_under_500") ++
  when (i.dti > 50) (fact "dti_over_50") ++
  when (i.amount ≤ 0) (fact "amount_not_positive") ++
  when (i.amount > typeLimit i.loanType) (fact "over_type_limit") ++
  when meets (fact "meets") ++
  when (i.dti > 40) (fact "dti_over_40") ++
  when (i.employment == "self_employed") (fact "self_employed")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 1: invalid (dead zone credit 580-620, DTI 43-47, age 72-74)", head := atom "invalid_application", body := [atom "dead_zone"] },
  { name := "line 1: invalid (field out of range)", head := atom "invalid_application", body := [atom "bad_data"] },
  { name := "line 2: manual review (risk level 3)", head := atom "manual_review_required", body := [atom "extreme_risk"], neg := [atom "invalid"] },
  { name := "line 2: manual review (loan over 500000)", head := atom "manual_review_required", body := [atom "big_loan"], neg := [atom "invalid"] },
  { name := "line 2: manual review (DTI over 45)", head := atom "manual_review_required", body := [atom "dti_over_45"], neg := [atom "invalid"] },
  { name := "line 3: rejected (age over 75)", head := atom "auto_rejected", body := [atom "age_over_75"], neg := [atom "invalid", atom "manual"] },
  { name := "line 3: rejected (credit under 500)", head := atom "auto_rejected", body := [atom "credit_under_500"], neg := [atom "invalid", atom "manual"] },
  { name := "line 3: rejected (DTI over 50)", head := atom "auto_rejected", body := [atom "dti_over_50"], neg := [atom "invalid", atom "manual"] },
  { name := "line 3: rejected (amount not positive)", head := atom "auto_rejected", body := [atom "amount_not_positive"], neg := [atom "invalid", atom "manual"] },
  { name := "line 3: rejected (over the loan-type limit)", head := atom "auto_rejected", body := [atom "over_type_limit"], neg := [atom "invalid", atom "manual"] },
  { name := "line 4: conditional (DTI over 40)", head := atom "conditional_approval", body := [atom "meets", atom "dti_over_40"], neg := [atom "invalid", atom "manual"] },
  { name := "line 4: conditional (self-employed)", head := atom "conditional_approval", body := [atom "meets", atom "self_employed"], neg := [atom "invalid", atom "manual"] },
  { name := "line 5: auto approved", head := atom "auto_approved", body := [atom "meets"],
    neg := [atom "invalid", atom "manual", atom "dti_over_40", atom "self_employed"] },
  { name := "approved flag (conditional)", head := atom "approved", body := [atom "conditional_approval"] },
  { name := "approved flag (auto)", head := atom "approved", body := [atom "auto_approved"] }
]

def templates : Templates := [("dead_zone", "credit 580-620 with DTI 43-47 and age 72-74"),
  ("bad_data", "a field is out of its valid range"), ("invalid", "the application is invalid"),
  ("extreme_risk", "risk level is Extreme (risk score over 70)"), ("big_loan", "the loan is over 500000"),
  ("dti_over_45", "DTI is over 45"), ("manual", "a manual-review trigger holds"),
  ("age_over_75", "age is over 75"), ("credit_under_500", "credit score is under 500"),
  ("dti_over_50", "DTI is over 50"), ("amount_not_positive", "the amount is not positive"),
  ("over_type_limit", "the amount is over the loan-type limit"), ("meets", "all basic requirements are met"),
  ("dti_over_40", "DTI is over 40"), ("self_employed", "the applicant is self-employed"),
  ("invalid_application", "the application is INVALID"), ("manual_review_required", "MANUAL REVIEW is required"),
  ("auto_rejected", "the application is AUTO-REJECTED"), ("conditional_approval", "CONDITIONAL approval"),
  ("auto_approved", "AUTO-APPROVED"), ("approved", "approved = true")]

def decisionNames : List String :=
  ["invalid_application", "manual_review_required", "auto_rejected", "conditional_approval", "auto_approved", "approved"]

def model : SpecModel := { encode := encode, rules := rules, templates := templates, decisions := decisionNames }

/-! ## The same function written directly: (classification, approved, rate) -/

def direct (i : Input) : String × Bool × Int :=
  if deadZone i || badData i then ("invalid_application", false, 0)
  else if riskLevel (riskScore i) ≥ 3 || i.amount > 500000 || i.dti > 45 then ("manual_review_required", false, 0)
  else if !(18 ≤ i.age && i.age ≤ 75 && i.credit ≥ 500 && monthlyIncome ≥ 2000 && i.dti ≤ 50 &&
            i.amount > 0 && i.amount ≤ typeLimit i.loanType) then ("auto_rejected", false, 0)
  else if i.dti > 40 || i.employment == "self_employed" then
    ("conditional_approval", true, rate i (riskLevel (riskScore i)))
  else ("auto_approved", true, rate i (riskLevel (riskScore i)))

/-! ## Theorems (all inputs) -/

/-- Q3: a manual-review decision is never an approval. -/
theorem manual_never_approved (i : Input) :
    (direct i).1 = "manual_review_required" → (direct i).2.1 = false := by
  unfold direct
  split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all

theorem riskLevel_lt3 (r : Int) : riskLevel r < 3 ↔ r ≤ 70 := by
  unfold riskLevel
  (repeat' split) <;> omega

/-- Q3 (converse form): an approval is never a manual-review decision, and no manual trigger holds. -/
theorem approved_means_no_trigger (i : Input) :
    (direct i).2.1 = true →
      (direct i).1 ≠ "manual_review_required" ∧ riskLevel (riskScore i) < 3 ∧ i.amount ≤ 500000 ∧ i.dti ≤ 45 := by
  unfold direct
  split
  · simp
  split
  · simp
  rename_i h1 h2
  simp only [Bool.not_eq_true'] at *
  split <;> simp_all
  all_goals (split <;> simp)

/-- The approved flag is true exactly for the two approval classifications. -/
theorem approved_iff (i : Input) :
    (direct i).2.1 = true ↔ ((direct i).1 = "conditional_approval" ∨ (direct i).1 = "auto_approved") := by
  unfold direct
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

/-- Q3: any valid application tripping a manual trigger (loan over 500000, DTI over 45, or risk level 3)
is manual review, so it is never approved, whatever its age or amount sign. -/
theorem trigger_means_manual (i : Input) (hv : deadZone i = false ∧ badData i = false)
    (h : riskLevel (riskScore i) ≥ 3 ∨ i.amount > 500000 ∨ i.dti > 45) :
    (direct i).1 = "manual_review_required" ∧ (direct i).2.1 = false := by
  obtain ⟨h1, h2⟩ := hv
  unfold direct
  rcases h with h | h | h <;> simp [h1, h2, h]

/-- Q2: for Excellent credit (>= 750) with DTI <= 45 the Extreme-risk trigger never fires. -/
theorem excellent_risk_not_extreme (i : Input) (hc : i.credit ≥ 750) (hd : i.dti ≤ 45) :
    riskLevel (riskScore i) < 3 := by
  rw [riskLevel_lt3]
  unfold riskScore
  (repeat' split) <;> omega

/-- Q2: for Excellent credit, manual review happens iff the data is valid and (loan > 500000 or DTI > 45). -/
theorem excellent_manual_iff (i : Input) (hc : i.credit ≥ 750) :
    (direct i).1 = "manual_review_required" ↔
      (badData i = false ∧ (i.amount > 500000 ∨ i.dti > 45)) := by
  have hdz : deadZone i = false := by simp [deadZone]; omega
  unfold direct
  rw [hdz]
  by_cases hb : badData i = true
  · simp [hb]
  · have hb' : badData i = false := by simpa using hb
    simp only [hb', Bool.or_false, Bool.false_eq_true, ite_false]
    by_cases h : i.amount > 500000 ∨ i.dti > 45
    · simp [h]
      rcases h with h | h <;> simp [h]
    · have h' : ¬ i.amount > 500000 ∧ ¬ i.dti > 45 := by omega
      have hr : riskLevel (riskScore i) < 3 :=
        excellent_risk_not_extreme i hc (by omega)
      have hr' : ¬ (3 ≤ riskLevel (riskScore i)) := by omega
      simp [h'.1, h'.2, hr']
      split <;> simp_all
      split <;> simp_all
