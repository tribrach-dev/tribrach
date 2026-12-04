import SpecKit

/-!
# market_maker.determine_quote_decision as Tribrach rules

Inputs: position, max_position, consecutive_adverse, volatility ("Low" |
"Medium" | "High"), spread_bps, market_depth, momentum.
Decisions: `full_size`, `reduced_size`, `no_quote`.

Line labels refer to the order of the checks in `determine_quote_decision`:
  1. dead zone (85 <= pct <= 95)  -> ReducedSize
  2. pct >= 100                   -> NoQuote
  3. High vol and pct < 80        -> FullSize (override)
  4. quorum of 6 conditions: score >= 4 FullSize, >= 2 ReducedSize, else NoQuote
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Vol | low | medium | high
deriving Repr, BEq, DecidableEq, Inhabited

def Vol.ofString : String → Except String Vol
  | "Low" => pure .low
  | "Medium" => pure .medium
  | "High" => pure .high
  | s => throw s!"unknown volatility regime {s}"

def Vol.isHigh : Vol → Bool
  | .high => true
  | _ => false

def Vol.toString : Vol → String
  | .low => "Low" | .medium => "Medium" | .high => "High"

structure Input where
  position : Int
  maxPosition : Int
  consecutiveAdverse : Int
  vol : Vol
  spreadBps : Int
  marketDepth : Int
  momentum : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { position := ← getInt j "position", maxPosition := ← getInt j "max_position",
         consecutiveAdverse := ← getInt j "consecutive_adverse",
         vol := ← Vol.ofString (← getStr j "volatility_regime"),
         spreadBps := ← getInt j "spread_bps", marketDepth := ← getInt j "market_depth",
         momentum := ← getInt j "momentum" }

def Input.toJson (i : Input) : Json := Json.mkObj [
  ("position", i.position), ("max_position", i.maxPosition),
  ("consecutive_adverse", i.consecutiveAdverse), ("volatility_regime", i.vol.toString),
  ("spread_bps", i.spreadBps), ("market_depth", i.marketDepth), ("momentum", i.momentum)]

/-- `_position_percentage`: Python `//` floors, so use `Int.fdiv`. -/
def pctOf (position maxPosition : Int) : Int :=
  if maxPosition == 0 then 0 else Int.fdiv ((position.natAbs : Int) * 100) maxPosition

def minSpread : Vol → Int
  | .low => 10 | .medium => 25 | .high => 50

def Input.pct (i : Input) : Int := pctOf i.position i.maxPosition
def Input.positionSafe (i : Input) : Bool := i.pct ≤ 70
def Input.spreadAdequate (i : Input) : Bool := i.spreadBps ≥ minSpread i.vol
def Input.noAdverse (i : Input) : Bool := !(i.consecutiveAdverse ≥ 3)
def Input.volOk (i : Input) : Bool := !i.vol.isHigh
def Input.depthGood (i : Input) : Bool := i.marketDepth ≥ 300
def Input.momentumOk (i : Input) : Bool := i.momentum.natAbs ≤ 50

def b2n (b : Bool) : Nat := if b then 1 else 0

def score (i : Input) : Nat :=
  b2n i.positionSafe + b2n i.spreadAdequate + b2n i.noAdverse + b2n i.volOk +
  b2n i.depthGood + b2n i.momentumOk

def facts (i : Input) : List Fact :=
  when (85 ≤ i.pct && i.pct ≤ 95) (fact "dead_zone") ++
  when (i.pct ≥ 100) (fact "at_max") ++
  when (i.vol.isHigh && i.pct < 80) (fact "vol_override") ++
  when i.positionSafe (fact "position_safe") ++
  when i.spreadAdequate (fact "spread_adequate") ++
  when i.noAdverse (fact "no_adverse") ++
  when i.volOk (fact "volatility_ok") ++
  when i.depthGood (fact "depth_good") ++
  when i.momentumOk (fact "momentum_ok") ++
  when (score i ≥ 4) (fact "score_4_plus") ++
  when (score i = 2 || score i = 3) (fact "score_2_or_3") ++
  when (score i ≤ 1) (fact "score_0_or_1")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 1: dead zone quotes reduced size", head := atom "reduced_size", body := [atom "dead_zone"] },
  { name := "line 2: at max position stops quoting", head := atom "no_quote", body := [atom "at_max"],
    neg := [atom "dead_zone"] },
  { name := "line 3: high volatility override quotes full size", head := atom "full_size",
    body := [atom "vol_override"], neg := [atom "dead_zone", atom "at_max"] },
  { name := "line 4: quorum of 4+ conditions quotes full size", head := atom "full_size",
    body := [atom "score_4_plus"], neg := [atom "dead_zone", atom "at_max", atom "vol_override"] },
  { name := "line 4: quorum of 2-3 conditions quotes reduced size", head := atom "reduced_size",
    body := [atom "score_2_or_3"], neg := [atom "dead_zone", atom "at_max", atom "vol_override"] },
  { name := "line 4: quorum of 0-1 conditions stops quoting", head := atom "no_quote",
    body := [atom "score_0_or_1"], neg := [atom "dead_zone", atom "at_max", atom "vol_override"] }
]

def templates : Templates := [
  ("dead_zone", "position is 85-95% of max (dead zone)"),
  ("at_max", "position is 100% of max or more"),
  ("vol_override", "volatility is High and position is under 80% of max"),
  ("position_safe", "position is at most 70% of max"),
  ("spread_adequate", "spread meets the minimum for the volatility regime"),
  ("no_adverse", "fewer than 3 consecutive adverse trades"),
  ("volatility_ok", "volatility is not High"),
  ("depth_good", "market depth is 300 or more"),
  ("momentum_ok", "absolute momentum is at most 50"),
  ("score_4_plus", "at least 4 of the 6 quorum conditions hold"),
  ("score_2_or_3", "2 or 3 of the 6 quorum conditions hold"),
  ("score_0_or_1", "at most 1 of the 6 quorum conditions holds"),
  ("full_size", "quote at full size"), ("reduced_size", "quote at reduced size"),
  ("no_quote", "do not quote")]

def model : SpecModel := { encode, rules, templates, decisions := ["full_size", "reduced_size", "no_quote"] }

/-- The decision as a function of the percentage and the six conditions (for proofs). -/
def core (pct : Int) (isHigh : Bool) (sc : Nat) : String :=
  if 85 ≤ pct && pct ≤ 95 then "reduced_size"
  else if pct ≥ 100 then "no_quote"
  else if isHigh && pct < 80 then "full_size"
  else if sc ≥ 4 then "full_size"
  else if sc ≥ 2 then "reduced_size"
  else "no_quote"

/-- The same function, written directly (as in the Python). -/
def direct (i : Input) : String := core i.pct (i.vol.isHigh) (score i)

/-! ## Properties -/

/-- Q3: in the dead zone the decision is always ReducedSize, so never FullSize. -/
theorem dead_zone_reduced (i : Input) (h : 85 ≤ i.pct ∧ i.pct ≤ 95) : direct i = "reduced_size" := by
  unfold direct core
  simp [h.1, h.2]

theorem dead_zone_never_full (i : Input) (h : 85 ≤ i.pct ∧ i.pct ≤ 95) : direct i ≠ "full_size" := by
  rw [dead_zone_reduced i h]; decide

theorem b2n_le (b : Bool) : b2n b ≤ 1 := by cases b <;> simp [b2n]
theorem b2n_false : b2n false = 0 := rfl

theorem core_full (pct : Int) (isHigh : Bool) (sc : Nat) (h : core pct isHigh sc = "full_size") :
    (isHigh = true ∧ pct < 80) ∨ (¬ (85 ≤ pct ∧ pct ≤ 95) ∧ pct < 100 ∧ sc ≥ 4) := by
  unfold core at h
  split at h
  · simp at h
  · rename_i hA
    split at h
    · simp at h
    · rename_i hB
      split at h
      · rename_i hC
        left; simpa using hC
      · rename_i hC
        split at h
        · rename_i hD
          right
          refine ⟨?_, ?_, hD⟩
          · intro hh; apply hA; simpa using hh
          · omega
        · split at h <;> simp at h

/-- Q2: FullSize with 3+ consecutive adverse trades happens in exactly two ways:
(a) High volatility override, pct < 80; (b) the quorum, with volatility not High
(adverse is a lost point, so 3 of the other 4 conditions are also needed). -/
theorem full_with_adverse (i : Input) (hadv : i.consecutiveAdverse ≥ 3) (h : direct i = "full_size") :
    (i.vol.isHigh = true ∧ i.pct < 80) ∨
    (i.vol.isHigh = false ∧ i.pct < 100 ∧ ¬ (85 ≤ i.pct ∧ i.pct ≤ 95) ∧
      b2n i.positionSafe + b2n i.spreadAdequate + b2n i.depthGood + b2n i.momentumOk ≥ 3) := by
  have hna : i.noAdverse = false := by simp [Input.noAdverse, hadv]
  have hs : score i = b2n i.positionSafe + b2n i.spreadAdequate + b2n i.volOk + b2n i.depthGood + b2n i.momentumOk := by
    unfold score; rw [hna, b2n_false]; omega
  rcases core_full _ _ _ h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · left; exact ⟨h1, h2⟩
  · by_cases hv : i.vol.isHigh = true
    · by_cases hp : i.pct < 80
      · exact Or.inl ⟨hv, hp⟩
      · exfalso
        have e1 : i.positionSafe = false := by simp [Input.positionSafe]; omega
        have e2 : i.volOk = false := by simp [Input.volOk, hv]
        rw [hs, e1, e2, b2n_false] at h3
        have := b2n_le i.spreadAdequate; have := b2n_le i.depthGood; have := b2n_le i.momentumOk
        omega
    · right
      have e2 : i.volOk = true := by simp [Input.volOk, hv]
      rw [hs, e2] at h3
      have : b2n true = 1 := rfl
      refine ⟨by simpa using hv, h2, h1, ?_⟩
      omega
