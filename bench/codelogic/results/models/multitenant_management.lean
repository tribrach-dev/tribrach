import SpecKit

/-!
# multitenant_management: determine_allocation_decision as rules

Python (model.py) order: throttle zone (75..85 % of *current* usage) denies;
non-active tenant denies; billing override (Current / GracePeriod / Overdue /
Suspended); then the tier threshold (Basic 60, Professional 75, Enterprise 90)
on the *new* usage percentage (current + requested).

`encode` computes each condition as a given fact. The Python integer division
`//` is floor division, so `Int.fdiv` is used.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  tier : String           -- "BASIC" | "PROFESSIONAL" | "ENTERPRISE"
  billing : String        -- "CURRENT" | "GRACE_PERIOD" | "OVERDUE" | "SUSPENDED"
  tenant : String         -- "ACTIVE" | "SUSPENDED" | "QUOTA_EXCEEDED"
  usage : Int
  quota : Int
  requested : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { tier := ← getStr j "tier", billing := ← getStr j "billing_status", tenant := ← getStr j "tenant_status",
         usage := ← getInt j "current_usage", quota := ← getInt j "quota_limit", requested := ← getInt j "requested_amount" }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("tier", i.tier), ("billing_status", i.billing), ("tenant_status", i.tenant),
    ("current_usage", i.usage), ("quota_limit", i.quota), ("requested_amount", i.requested)]

def pct (usage quota : Int) : Int := if quota == 0 then 100 else Int.fdiv (usage * 100) quota

def threshold (tier : String) : Int :=
  if tier == "BASIC" then 60 else if tier == "PROFESSIONAL" then 75 else 90

def facts (i : Input) : List Fact :=
  let p := pct i.usage i.quota
  let np := pct (i.usage + i.requested) i.quota
  let throttle := decide (75 ≤ p ∧ p ≤ 85)
  let active := i.tenant == "ACTIVE"
  when throttle (fact "throttle") ++
  when (!throttle && !active) (fact "inactive") ++
  when (!throttle && active) (fact "gate_ok") ++
  when (i.tier == "BASIC") (fact "basic") ++
  when (i.tier == "PROFESSIONAL") (fact "professional") ++
  when (i.tier == "ENTERPRISE") (fact "enterprise") ++
  when (i.billing == "CURRENT") (fact "current") ++
  when (i.billing == "GRACE_PERIOD") (fact "grace") ++
  when (i.billing == "OVERDUE") (fact "overdue") ++
  when (i.billing == "SUSPENDED") (fact "suspended") ++
  when (p ≥ 70) (fact "usage_ge_70") ++
  when (p < 70) (fact "usage_lt_70") ++
  when (i.tier == "ENTERPRISE" && p < 50) (fact "overdue_review_ok") ++
  when (np > threshold i.tier) (fact "over_threshold") ++
  when (!decide (np > threshold i.tier)) (fact "within_threshold")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "throttle zone: denied", head := atom "denied", body := [atom "throttle"] },
  { name := "tenant not active: denied", head := atom "denied", body := [atom "inactive"] },
  { name := "billing Suspended: denied", head := atom "denied", body := [atom "gate_ok", atom "suspended"] },
  { name := "billing Overdue: denied", head := atom "denied", body := [atom "gate_ok", atom "overdue"],
    neg := [atom "overdue_review_ok"] },
  { name := "billing Overdue, Enterprise <50%: requires review", head := atom "requires_review",
    body := [atom "gate_ok", atom "overdue", atom "overdue_review_ok"] },
  { name := "billing GracePeriod, usage>=70%: denied", head := atom "denied",
    body := [atom "gate_ok", atom "grace", atom "usage_ge_70"] },
  { name := "billing Current, new usage over tier threshold: partially approved", head := atom "partially_approved",
    body := [atom "gate_ok", atom "current", atom "over_threshold"] },
  { name := "billing Current, within tier threshold: fully approved", head := atom "fully_approved",
    body := [atom "gate_ok", atom "current", atom "within_threshold"] },
  { name := "GracePeriod <70%, Enterprise, over tier threshold: partially approved", head := atom "partially_approved",
    body := [atom "gate_ok", atom "grace", atom "usage_lt_70", atom "enterprise", atom "over_threshold"] },
  { name := "GracePeriod <70%, Enterprise, within tier threshold: fully approved", head := atom "fully_approved",
    body := [atom "gate_ok", atom "grace", atom "usage_lt_70", atom "enterprise", atom "within_threshold"] },
  { name := "GracePeriod <70%, non-Enterprise, over tier threshold: denied", head := atom "denied",
    body := [atom "gate_ok", atom "grace", atom "usage_lt_70", atom "over_threshold"],
    neg := [atom "enterprise"] },
  { name := "GracePeriod <70%, non-Enterprise, within tier threshold: partially approved", head := atom "partially_approved",
    body := [atom "gate_ok", atom "grace", atom "usage_lt_70", atom "within_threshold"],
    neg := [atom "enterprise"] }
]

def templates : Templates := [
  ("throttle", "current usage is in the throttle zone (75-85%)"),
  ("inactive", "the tenant is not ACTIVE (and not in the throttle zone)"),
  ("gate_ok", "not in the throttle zone and the tenant is ACTIVE"),
  ("basic", "tier is Basic"), ("professional", "tier is Professional"), ("enterprise", "tier is Enterprise"),
  ("current", "billing is Current"), ("grace", "billing is GracePeriod"),
  ("overdue", "billing is Overdue"), ("suspended", "billing is Suspended"),
  ("usage_ge_70", "current usage is 70% or more"), ("usage_lt_70", "current usage is under 70%"),
  ("overdue_review_ok", "Enterprise with current usage under 50%"),
  ("over_threshold", "new usage % is over the tier threshold"),
  ("within_threshold", "new usage % is within the tier threshold"),
  ("fully_approved", "FULLY_APPROVED"), ("partially_approved", "PARTIALLY_APPROVED"),
  ("denied", "DENIED"), ("requires_review", "REQUIRES_REVIEW")]

def decs : List String := ["fully_approved", "partially_approved", "denied", "requires_review"]

def model : SpecModel := { encode, rules, templates, decisions := decs }

/-- The same function, written directly. -/
def direct (i : Input) : String :=
  let p := pct i.usage i.quota
  let np := pct (i.usage + i.requested) i.quota
  let th := threshold i.tier
  if 75 ≤ p ∧ p ≤ 85 then "denied"
  else if i.tenant != "ACTIVE" then "denied"
  else if i.billing == "CURRENT" then (if np > th then "partially_approved" else "fully_approved")
  else if i.billing == "GRACE_PERIOD" then
    (if p ≥ 70 then "denied"
     else if i.tier == "ENTERPRISE" then (if np > th then "partially_approved" else "fully_approved")
     else (if np > th then "denied" else "partially_approved"))
  else if i.billing == "OVERDUE" then
    (if i.tier == "ENTERPRISE" && p < 50 then "requires_review" else "denied")
  else "denied"

/-! Q2: Basic + GracePeriod is never FullyApproved. -/
theorem basic_grace_never_full (i : Input) (h1 : i.tier = "BASIC") (h2 : i.billing = "GRACE_PERIOD") :
    direct i ≠ "fully_approved" := by
  unfold direct
  simp [h1, h2]
  all_goals (try split)
  all_goals (try split)
  all_goals (try split)
  all_goals (try split)
  all_goals simp

/-- Q2 (any non-Enterprise tier). -/
theorem nonent_grace_never_full (i : Input) (h1 : i.tier ≠ "ENTERPRISE") (h2 : i.billing = "GRACE_PERIOD") :
    direct i ≠ "fully_approved" := by
  unfold direct
  have h3 : (i.tier == "ENTERPRISE") = false := by simpa using h1
  simp [h2, h3]
  all_goals (try split)
  all_goals (try split)
  all_goals (try split)
  all_goals (try split)
  all_goals simp

/-- Q3: Enterprise + Current is NOT always fully approved: counterexample, throttle zone (usage 80/100). -/
theorem ent_current_can_be_denied :
    direct ⟨"ENTERPRISE", "CURRENT", "ACTIVE", 80, 100, 0⟩ = "denied" := by decide

/-- Q3: ... and can be only partially approved when new usage exceeds 90%. -/
theorem ent_current_can_be_partial :
    direct ⟨"ENTERPRISE", "CURRENT", "ACTIVE", 50, 100, 41⟩ = "partially_approved" := by decide

/-- Q3: exact characterisation: Enterprise + Current + ACTIVE is fully approved iff current % outside 75..85 and new % ≤ 90. -/
theorem ent_current_full_iff (i : Input) (h1 : i.tier = "ENTERPRISE") (h2 : i.billing = "CURRENT") (h3 : i.tenant = "ACTIVE") :
    direct i = "fully_approved" ↔
      (¬ (75 ≤ pct i.usage i.quota ∧ pct i.usage i.quota ≤ 85) ∧ pct (i.usage + i.requested) i.quota ≤ 90) := by
  unfold direct threshold
  simp [h1, h2, h3]
  split <;> simp_all <;> omega
