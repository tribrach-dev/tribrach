import SpecKit

/-!
# options_market_maker: determine_quote_decision as rules

Python (model.py) is modelled branch by branch. Moneyness uses Python floor
division (`Int.fdiv`); strike = 0 raises in Python and is outside the model
(Lean's fdiv gives 0), so inputs are assumed to have strike > 0.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  optionType : String   -- "Call" | "Put"
  underlying : Int
  strike : Int
  volBps : Int
  days : Int
  deltaPct : Int
  maxDeltaPct : Int
  position : Int
  maxPosition : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { optionType := ← getStr j "option_type", underlying := ← getInt j "underlying_price",
         strike := ← getInt j "strike", volBps := ← getInt j "vol_bps", days := ← getInt j "days_to_expiry",
         deltaPct := ← getInt j "delta_pct", maxDeltaPct := ← getInt j "max_delta_pct",
         position := ← getInt j "position_count", maxPosition := ← getInt j "max_position" }

def Input.toJson (i : Input) : Json := Json.mkObj [("option_type", i.optionType), ("underlying_price", i.underlying),
  ("strike", i.strike), ("vol_bps", i.volBps), ("days_to_expiry", i.days), ("delta_pct", i.deltaPct),
  ("max_delta_pct", i.maxDeltaPct), ("position_count", i.position), ("max_position", i.maxPosition)]

def ratio (i : Input) : Int := Int.fdiv (i.underlying * 100) i.strike

/-- DeepITM or DeepOTM (the only moneyness classes the decision depends on). -/
def isDeep (i : Input) : Bool :=
  if i.optionType == "Call" then ratio i ≥ 120 || ratio i < 80
  else ratio i ≤ 80 || ratio i > 120

def atLimit (i : Input) : Bool := i.position ≥ i.maxPosition
def deltaBad (i : Input) : Bool := !(i.deltaPct ≤ i.maxDeltaPct && i.deltaPct ≥ -i.maxDeltaPct)
def extreme (i : Input) : Bool := i.volBps ≥ 5000
def soon (i : Input) : Bool := i.days ≤ 7

def facts (i : Input) : List Fact :=
  when (atLimit i) (fact "at_limit") ++
  when (deltaBad i) (fact "delta_bad") ++
  when (atLimit i || deltaBad i) (fact "blocked") ++
  when (extreme i) (fact "extreme") ++
  when (soon i) (fact "soon") ++
  when (isDeep i) (fact "deep")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 'at_limit': inventory at limit halts", head := atom "halt_quoting", body := [atom "at_limit"] },
  { name := "line 'delta_ok': delta out of limits halts", head := atom "halt_quoting", body := [atom "delta_bad"],
    neg := [atom "at_limit"] },
  { name := "line 'high_vol and expiry_soon': extreme vol near expiry halts", head := atom "halt_quoting",
    body := [atom "extreme", atom "soon"], neg := [atom "blocked"] },
  -- elif high_vol or expiry_soon: quote, widen, reduce
  { name := "line 'elif high_vol or expiry_soon': extreme vol quotes wide and small", head := atom "provide_quote",
    body := [atom "extreme"], neg := [atom "blocked", atom "soon"] },
  { name := "line 'elif high_vol or expiry_soon': extreme vol quotes wide and small", head := atom "widen_spread",
    body := [atom "extreme"], neg := [atom "blocked", atom "soon"] },
  { name := "line 'elif high_vol or expiry_soon': extreme vol quotes wide and small", head := atom "reduce_size",
    body := [atom "extreme"], neg := [atom "blocked", atom "soon"] },
  { name := "line 'elif high_vol or expiry_soon': near expiry quotes wide and small", head := atom "provide_quote",
    body := [atom "soon"], neg := [atom "blocked", atom "extreme"] },
  { name := "line 'elif high_vol or expiry_soon': near expiry quotes wide and small", head := atom "widen_spread",
    body := [atom "soon"], neg := [atom "blocked", atom "extreme"] },
  { name := "line 'elif high_vol or expiry_soon': near expiry quotes wide and small", head := atom "reduce_size",
    body := [atom "soon"], neg := [atom "blocked", atom "extreme"] },
  -- else: normal quoting
  { name := "line 'else': normal quoting", head := atom "provide_quote", body := [],
    neg := [atom "blocked", atom "extreme", atom "soon"] },
  { name := "line 'else': deep ITM/OTM widens spread", head := atom "widen_spread", body := [atom "deep"],
    neg := [atom "blocked", atom "extreme", atom "soon"] }
]

def templates : Templates := [("at_limit", "position_count >= max_position"),
  ("delta_bad", "delta is outside [-max_delta_pct, max_delta_pct]"), ("blocked", "inventory or delta limit breached"),
  ("extreme", "vol_bps >= 5000 (Extreme)"), ("soon", "days_to_expiry <= 7"), ("deep", "option is DeepITM or DeepOTM"),
  ("provide_quote", "a quote is provided"), ("widen_spread", "the spread is widened"),
  ("reduce_size", "the size is reduced"), ("halt_quoting", "quoting is halted")]

def decisionNames : List String := ["provide_quote", "widen_spread", "reduce_size", "halt_quoting"]

def model : SpecModel := { encode, rules, templates, decisions := decisionNames }

/-- The same function, written directly: (provide, widen, reduce, halt). -/
def direct (i : Input) : Bool × Bool × Bool × Bool :=
  if atLimit i then (false, false, false, true)
  else if deltaBad i then (false, false, false, true)
  else if extreme i && soon i then (false, false, false, true)
  else if extreme i || soon i then (true, true, true, false)
  else (true, isDeep i, false, false)

/-- Q2: a quote is never provided when delta exceeds the limit (`delta_pct > max_delta_pct`). -/
theorem no_quote_when_delta_exceeded (i : Input) (h : i.deltaPct > i.maxDeltaPct) :
    (direct i).1 = false := by
  have hd : deltaBad i = true := by simp [deltaBad]; omega
  unfold direct
  simp [hd]

/-- Also below the lower bound. -/
theorem no_quote_when_delta_below (i : Input) (h : i.deltaPct < -i.maxDeltaPct) :
    (direct i).1 = false := by
  have hd : deltaBad i = true := by simp [deltaBad]; omega
  unfold direct
  simp [hd]

/-- Q3: Extreme vol and days <= 7 never quotes. -/
theorem no_quote_extreme_and_soon (i : Input) (hv : i.volBps ≥ 5000) (hd : i.days ≤ 7) :
    (direct i).1 = false := by
  have he : extreme i = true := by simp [extreme]; omega
  have hs : soon i = true := by simp [soon]; omega
  unfold direct
  simp [he, hs]

/-- Exactly when a quote is provided. -/
theorem quote_iff (i : Input) :
    (direct i).1 = true ↔ (i.position < i.maxPosition ∧ -i.maxDeltaPct ≤ i.deltaPct ∧ i.deltaPct ≤ i.maxDeltaPct
      ∧ ¬ (i.volBps ≥ 5000 ∧ i.days ≤ 7)) := by
  unfold direct atLimit deltaBad extreme soon
  by_cases h1 : i.position ≥ i.maxPosition <;> by_cases h2 : i.deltaPct ≤ i.maxDeltaPct <;>
    by_cases h3 : i.deltaPct ≥ -i.maxDeltaPct <;> by_cases h4 : i.volBps ≥ 5000 <;> by_cases h5 : i.days ≤ 7 <;>
    simp [h1, h2, h3, h4, h5] <;> omega

/-- Halt and provide are exclusive and exhaustive. -/
theorem halt_xor_provide (i : Input) : (direct i).1 = !(direct i).2.2.2 := by
  unfold direct
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all
