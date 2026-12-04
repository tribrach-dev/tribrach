import SpecKit

/-!
# smart_contract_supply_chain: determine_contract_validity

Models `model.py`. Decisions: `approved`/`rejected`, `audit` (requires_audit),
`penalty` (penalty_applies). Each early `return` of the Python is one rule;
the checks run in order, so each rule negates the earlier failures.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Role | supplier | buyer | logistics deriving Repr, DecidableEq, Inhabited
inductive Cat | electronics | pharma | food | chemicals deriving Repr, DecidableEq, Inhabited
inductive Jur | us | eu | apac deriving Repr, DecidableEq, Inhabited

def Role.str : Role → String | .supplier => "Supplier" | .buyer => "Buyer" | .logistics => "Logistics"
def Cat.str : Cat → String | .electronics => "Electronics" | .pharma => "Pharmaceuticals" | .food => "Food" | .chemicals => "Chemicals"
def Jur.str : Jur → String | .us => "US" | .eu => "EU" | .apac => "APAC"

structure Input where
  role : Role
  category : Cat
  jurisdiction : Jur
  has_iso9001 : Bool
  has_fda : Bool
  has_ce : Bool
  has_haccp : Bool
  reputation_score : Int
  payment_advance_pct : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  let role ← match ← getStr j "role" with
    | "Supplier" => pure Role.supplier | "Buyer" => pure .buyer | "Logistics" => pure .logistics
    | s => throw s!"bad role {s}"
  let category ← match ← getStr j "category" with
    | "Electronics" => pure Cat.electronics | "Pharmaceuticals" => pure .pharma | "Food" => pure .food
    | "Chemicals" => pure .chemicals | s => throw s!"bad category {s}"
  let jurisdiction ← match ← getStr j "jurisdiction" with
    | "US" => pure Jur.us | "EU" => pure .eu | "APAC" => pure .apac | s => throw s!"bad jurisdiction {s}"
  pure { role, category, jurisdiction,
         has_iso9001 := ← getBool j "has_iso9001", has_fda := ← getBool j "has_fda",
         has_ce := ← getBool j "has_ce", has_haccp := ← getBool j "has_haccp",
         reputation_score := ← getInt j "reputation_score", payment_advance_pct := ← getInt j "payment_advance_pct" }

def Input.toJson (i : Input) : Json := Json.mkObj [
  ("role", i.role.str), ("category", i.category.str), ("jurisdiction", i.jurisdiction.str),
  ("has_iso9001", i.has_iso9001), ("has_fda", i.has_fda), ("has_ce", i.has_ce), ("has_haccp", i.has_haccp),
  ("reputation_score", i.reputation_score), ("payment_advance_pct", i.payment_advance_pct)]

/-- Conditions as Bool, shared by `facts` and `direct`. -/
def jurBlocked (i : Input) : Bool := i.jurisdiction == .eu && i.category == .chemicals
def partyBad (i : Input) : Bool := i.role == .logistics && !(i.category == .food || i.category == .electronics)
def isoOk (i : Input) : Bool := i.has_iso9001            -- every category requires ISO9001
def fdaOk (i : Input) : Bool := i.category != .pharma || i.has_fda
def ceOk (i : Input) : Bool := i.category != .electronics || i.has_ce
def haccpOk (i : Input) : Bool := i.category != .food || i.has_haccp
def stdMissing (i : Input) : Bool := !(isoOk i && fdaOk i && ceOk i && haccpOk i)

def facts (i : Input) : List Fact :=
  when (jurBlocked i) (fact "jurisdiction_blocks") ++
  when (partyBad i) (fact "party_not_certified") ++
  when (stdMissing i) (fact "standard_missing") ++
  when (i.reputation_score < 70) (fact "low_reputation") ++
  when (i.payment_advance_pct < 30) (fact "low_advance") ++
  when (i.category == .pharma) (fact "mandatory_audit_category")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 'jurisdiction_ok': jurisdiction forbids the category", head := atom "rejected", body := [atom "jurisdiction_blocks"] },
  { name := "line 'party_ok': party not certified for the category", head := atom "rejected", body := [atom "party_not_certified"],
    neg := [atom "jurisdiction_blocks"] },
  { name := "line 'standards_ok': required standard missing", head := atom "rejected", body := [atom "standard_missing"],
    neg := [atom "jurisdiction_blocks", atom "party_not_certified"] },
  { name := "line 'standards_ok': missing standard carries a penalty", head := atom "penalty", body := [atom "standard_missing"],
    neg := [atom "jurisdiction_blocks", atom "party_not_certified"] },
  { name := "line 'reputation_ok': reputation below 70", head := atom "rejected", body := [atom "low_reputation"],
    neg := [atom "jurisdiction_blocks", atom "party_not_certified", atom "standard_missing"] },
  { name := "line 'reputation_ok': low reputation requires audit", head := atom "audit", body := [atom "low_reputation"],
    neg := [atom "jurisdiction_blocks", atom "party_not_certified", atom "standard_missing"] },
  { name := "line 'payment_ok': advance below 30%", head := atom "rejected", body := [atom "low_advance"],
    neg := [atom "jurisdiction_blocks", atom "party_not_certified", atom "standard_missing", atom "low_reputation"] },
  { name := "line 'payment_ok': risky payment carries a penalty", head := atom "penalty", body := [atom "low_advance"],
    neg := [atom "jurisdiction_blocks", atom "party_not_certified", atom "standard_missing", atom "low_reputation"] },
  { name := "final return: all checks passed, approved", head := atom "approved", body := [],
    neg := [atom "jurisdiction_blocks", atom "party_not_certified", atom "standard_missing", atom "low_reputation", atom "low_advance"] },
  { name := "final return: approved pharmaceutical needs mandatory audit", head := atom "audit", body := [atom "mandatory_audit_category"],
    neg := [atom "jurisdiction_blocks", atom "party_not_certified", atom "standard_missing", atom "low_reputation", atom "low_advance"] }
]

def templates : Templates := [
  ("jurisdiction_blocks", "the jurisdiction (EU) forbids this category (Chemicals)"),
  ("party_not_certified", "the party is Logistics and the category is not Food/Electronics"),
  ("standard_missing", "a certification the category requires is missing"),
  ("low_reputation", "reputation is under 70"), ("low_advance", "payment advance is under 30%"),
  ("mandatory_audit_category", "the category is Pharmaceuticals"),
  ("approved", "the contract is approved"), ("rejected", "the contract is rejected"),
  ("audit", "an audit is required"), ("penalty", "a penalty applies")]

def model : SpecModel := { encode, rules, templates, decisions := ["approved", "rejected", "audit", "penalty"] }

/-- (approved, requires_audit, penalty_applies), written directly like the Python. -/
def direct (i : Input) : Bool × Bool × Bool :=
  if jurBlocked i then (false, false, false)
  else if partyBad i then (false, false, false)
  else if stdMissing i then (false, false, true)
  else if i.reputation_score < 70 then (false, true, false)
  else if i.payment_advance_pct < 30 then (false, false, true)
  else (true, i.category == .pharma, false)

/-- Approved pharma contracts always have the FDA certification. -/
theorem pharma_approved_needs_fda (i : Input) (h : i.category = .pharma)
    (ha : (direct i).1 = true) : i.has_fda = true := by
  cases hf : i.has_fda
  · have hs : stdMissing i = true := by simp [stdMissing, fdaOk, h, hf]
    unfold direct at ha
    split at ha
    · simp at ha
    · split at ha
      · simp at ha
      · simp [hs] at ha
  · rfl

/-- Approved pharma contracts always require audit. -/
theorem pharma_approved_requires_audit (i : Input) (h : i.category = .pharma)
    (ha : (direct i).1 = true) : (direct i).2.1 = true := by
  unfold direct at *
  split at ha
  · simp at ha
  · rename_i h1
    simp only [h1]
    split at ha
    · simp at ha
    · rename_i h2
      simp only [h2]
      split at ha
      · simp at ha
      · rename_i h3
        simp only [h3]
        split at ha
        · simp at ha
        · rename_i h4
          simp only [h4]
          split at ha
          · simp at ha
          · rename_i h5
            simp [h5, h]
