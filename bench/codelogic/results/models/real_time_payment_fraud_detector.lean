import SpecKit

/-!
# real_time_payment_fraud_detector: `determine_fraud_decision` as rules

Models model.py. Amounts (`amount`, `amount_24h`) are `Int` here (Python floats);
every threshold is a strict/non-strict integer comparison, so integer inputs hit
every boundary, but fractional amounts such as 1000.5 are not modelled.
Python's `//` on the (never negative) score product equals Lean's `/` on `Int`.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Cat | grocery | online_retail | casino | crypto
deriving Repr, DecidableEq, Inhabited

inductive Dev | trusted | unverified | suspicious
deriving Repr, DecidableEq, Inhabited

inductive Tm | business | evening | late_night
deriving Repr, DecidableEq, Inhabited

def Cat.parse : String → Except String Cat
  | "grocery" => pure .grocery | "online_retail" => pure .online_retail
  | "casino" => pure .casino | "crypto" => pure .crypto
  | s => throw s!"bad category {s}"
def Cat.str : Cat → String
  | .grocery => "grocery" | .online_retail => "online_retail" | .casino => "casino" | .crypto => "crypto"
def Dev.parse : String → Except String Dev
  | "trusted" => pure .trusted | "unverified" => pure .unverified | "suspicious" => pure .suspicious
  | s => throw s!"bad device_trust {s}"
def Dev.str : Dev → String
  | .trusted => "trusted" | .unverified => "unverified" | .suspicious => "suspicious"
def Tm.parse : String → Except String Tm
  | "business" => pure .business | "evening" => pure .evening | "late_night" => pure .late_night
  | s => throw s!"bad transaction_time {s}"
def Tm.str : Tm → String
  | .business => "business" | .evening => "evening" | .late_night => "late_night"

structure Input where
  category : Cat
  amount : Int
  device_trust : Dev
  transaction_time : Tm
  account_age : Int
  tx_count_24h : Int
  amount_24h : Int
  location_changes : Int
  consecutive_failures : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { category := ← Cat.parse (← getStr j "category"), amount := ← getInt j "amount",
         device_trust := ← Dev.parse (← getStr j "device_trust"),
         transaction_time := ← Tm.parse (← getStr j "transaction_time"),
         account_age := ← getInt j "account_age", tx_count_24h := ← getInt j "tx_count_24h",
         amount_24h := ← getInt j "amount_24h", location_changes := ← getInt j "location_changes",
         consecutive_failures := ← getInt j "consecutive_failures" }

def Input.toJson (i : Input) : Json := Json.mkObj [
  ("category", i.category.str), ("amount", i.amount), ("device_trust", i.device_trust.str),
  ("transaction_time", i.transaction_time.str), ("account_age", i.account_age),
  ("tx_count_24h", i.tx_count_24h), ("amount_24h", i.amount_24h),
  ("location_changes", i.location_changes), ("consecutive_failures", i.consecutive_failures)]

/-! ## The code, directly -/

def baseRisk (c : Cat) (amount : Int) : Int :=
  match c with
  | .grocery => 5
  | .online_retail => if amount > 500 then 20 else 10
  | .casino => 40
  | .crypto => 50

def devMult : Dev → Int
  | .trusted => 100 | .unverified => 150 | .suspicious => 250

def timeMult (t : Tm) (c : Cat) : Int :=
  match t with
  | .late_night => (match c with | .casino => 180 | .crypto => 170 | _ => 130)
  | .evening => 110
  | .business => 100

def riskOf (i : Input) : Int :=
  (baseRisk i.category i.amount * devMult i.device_trust * timeMult i.transaction_time i.category) / 10000

def deadZone (i : Input) : Bool :=
  985 ≤ i.amount && i.amount ≤ 1015 && 48 ≤ riskOf i && riskOf i ≤ 52 &&
  363 ≤ i.account_age && i.account_age ≤ 367

def oobOf (i : Input) : Bool :=
  i.amount < 0 || i.amount > 10000 || riskOf i < 0 || riskOf i > 100 || i.account_age < 0

def isValid (i : Input) : Bool := !(deadZone i || oobOf i)

def trustedOld (i : Input) : Bool := i.device_trust == .trusted && i.account_age > 365

/-- `check_amount_threshold` (the override: `not needs_review` is `False`). -/
def amountReview (i : Input) : Bool := i.amount > 1000 && !trustedOld i

def velocityRisk (i : Input) : Bool :=
  let n := (if i.tx_count_24h > 10 then 1 else 0) + (if i.amount_24h > 2000 then 1 else 0) +
           (if i.location_changes > 3 then 1 else 0) + (if i.consecutive_failures > 2 then 1 else 0)
  decide (n ≥ 2)

/-- (allow_transaction, require_2fa, flag_for_review, risk_score) -/
def direct (i : Input) : Bool × Bool × Bool × Int :=
  if !isValid i then (false, false, false, 0)
  else
    let r := riskOf i
    (decide (r < 60) && !velocityRisk i,
     (decide (40 ≤ r) && decide (r < 60)) || (i.amount > 500 && i.device_trust != .trusted),
     amountReview i || velocityRisk i || decide (r ≥ 70),
     r)

/-! ## The rules -/

def facts (i : Input) : List Fact :=
  let r := riskOf i
  when (!isValid i) (fact "invalid") ++
  when (i.amount > 10000 || i.amount < 0 || i.account_age < 0) (fact "out_of_bounds") ++
  when (r > 100 || r < 0) (fact "risk_out_of_range") ++
  when (deadZone i) (fact "dead_zone") ++
  when (r < 60) (fact "risk_below_60") ++
  when (40 ≤ r && r < 60) (fact "risk_40_to_59") ++
  when (r ≥ 70) (fact "risk_70_plus") ++
  when (i.amount > 1000) (fact "large_amount") ++
  when (trustedOld i) (fact "trusted_old_account") ++
  when (i.amount > 500 && i.device_trust != .trusted) (fact "over_500_untrusted") ++
  when (i.tx_count_24h > 10) (fact "many_tx") ++
  when (i.amount_24h > 2000) (fact "high_24h_amount") ++
  when (i.location_changes > 3) (fact "many_locations") ++
  when (i.consecutive_failures > 2) (fact "many_failures") ++
  when (velocityRisk i) (fact "velocity_risk")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "invalid: amount or age out of bounds -> nothing allowed", head := atom "blocked", body := [atom "out_of_bounds"] },
  { name := "invalid: risk score over 100 -> nothing allowed", head := atom "blocked",
    body := [atom "risk_out_of_range"], neg := [atom "out_of_bounds"] },
  { name := "invalid: dead zone -> nothing allowed", head := atom "blocked", body := [atom "dead_zone"] },
  { name := "allow = risk < 60 and not velocity_risk", head := atom "allow",
    body := [atom "risk_below_60"], neg := [atom "invalid", atom "velocity_risk"] },
  { name := "2fa: risk in 40..59", head := atom "require_2fa", body := [atom "risk_40_to_59"], neg := [atom "invalid"] },
  { name := "2fa: amount > 500 on untrusted device", head := atom "require_2fa",
    body := [atom "over_500_untrusted"], neg := [atom "invalid"] },
  { name := "review: amount > 1000 (not trusted old account)", head := atom "flag_for_review",
    body := [atom "large_amount"], neg := [atom "trusted_old_account", atom "invalid"] },
  { name := "review: velocity quorum (2 of 4)", head := atom "flag_for_review",
    body := [atom "velocity_risk"], neg := [atom "invalid"] },
  { name := "review: risk >= 70", head := atom "flag_for_review", body := [atom "risk_70_plus"], neg := [atom "invalid"] }
]

def templates : Templates := [
  ("invalid", "the input is invalid (dead zone or out of bounds)"),
  ("out_of_bounds", "amount < 0, amount > 10000 or age < 0"), ("risk_out_of_range", "risk score outside 0..100"), ("dead_zone", "amount 985-1015, risk 48-52, age 363-367"),
  ("risk_below_60", "risk score < 60"), ("risk_40_to_59", "risk score 40..59"), ("risk_70_plus", "risk score >= 70"),
  ("large_amount", "amount > 1000"), ("trusted_old_account", "trusted device and account older than 365 days"),
  ("over_500_untrusted", "amount > 500 on an untrusted device"),
  ("many_tx", "more than 10 tx in 24h"), ("high_24h_amount", "more than 2000 in 24h"),
  ("many_locations", "more than 3 location changes"), ("many_failures", "more than 2 consecutive failures"),
  ("velocity_risk", "at least 2 of the 4 velocity factors"),
  ("blocked", "transaction is rejected as invalid (no allow, no 2FA, no review)"),
  ("allow", "the transaction is allowed"), ("require_2fa", "2FA is required"),
  ("flag_for_review", "the transaction is flagged for review")]

def model : SpecModel :=
  { encode := encode, rules := rules, templates := templates,
    decisions := ["allow", "require_2fa", "flag_for_review", "blocked"] }

/-! ## Theorems (every input) -/

theorem velocity_quorum (i : Input) : velocityRisk i = true →
    2 ≤ ((if i.tx_count_24h > 10 then 1 else 0) + (if i.amount_24h > 2000 then 1 else 0) +
         (if i.location_changes > 3 then 1 else 0) + (if i.consecutive_failures > 2 then 1 else 0) : Nat) := by
  unfold velocityRisk; simp

/-- Q2: a casino transaction is allowed only on a trusted device, never late night,
    with no velocity risk, and it then always needs 2FA. -/
theorem casino_allowed_only_if (i : Input) (hc : i.category = .casino) :
    (direct i).1 = true →
      i.device_trust = .trusted ∧ i.transaction_time ≠ .late_night ∧ velocityRisk i = false
      ∧ (direct i).2.1 = true := by
  intro h
  obtain ⟨c, a, d, t, ag, n, a24, l, f⟩ := i
  simp only at hc; subst hc
  cases d <;> cases t <;>
    simp [direct, isValid, deadZone, oobOf, riskOf, baseRisk, devMult, timeMult] at h ⊢ <;>
    split at h <;> simp_all <;> split <;> simp_all <;> omega

/-- Q2, converse: such a casino transaction is allowed whenever it is within bounds. -/
theorem casino_allowed_when (i : Input) (hc : i.category = .casino) (hd : i.device_trust = .trusted)
    (ht : i.transaction_time ≠ .late_night) (hv : velocityRisk i = false)
    (h0 : 0 ≤ i.amount) (h1 : i.amount ≤ 10000) (ha : 0 ≤ i.account_age) :
    (direct i).1 = true := by
  obtain ⟨c, a, d, t, ag, n, a24, l, f⟩ := i
  simp only at hc hd; subst hc; subst hd
  cases t <;> simp at ht <;>
    simp [direct, isValid, deadZone, oobOf, riskOf, baseRisk, devMult, timeMult] <;>
    simp_all <;> (have hb : ¬((a < 0 ∨ 10000 < a) ∨ ag < 0) := (by omega); simp [hb])

/-- Q3: an amount over 1000 avoids review only if it is blocked as invalid
    (amount > 10000 or dead zone), or it is a trusted old account with no velocity
    risk and risk < 70. -/
theorem large_amount_unflagged (i : Input) (h : i.amount > 1000) :
    (direct i).2.2.1 = false →
      isValid i = false ∨ (trustedOld i = true ∧ velocityRisk i = false ∧ riskOf i < 70) := by
  unfold direct
  by_cases hv : isValid i = true
  · simp [hv, amountReview, h]
    intro h1 h2 h3
    simp_all
  · simp at hv; simp [hv]

/-- Q3: any large amount on a non-(trusted old) account that is valid is flagged. -/
theorem large_amount_flagged (i : Input) (h : i.amount > 1000) (hv : isValid i = true)
    (ht : trustedOld i = false) : (direct i).2.2.1 = true := by
  simp [direct, hv, amountReview, h, ht]

/-- Amounts over 10000 are rejected without a review flag. -/
theorem huge_blocked_unflagged (i : Input) (h : i.amount > 10000) : direct i = (false, false, false, 0) := by
  have : isValid i = false := by simp [isValid, oobOf, h]
  simp [direct, this]
