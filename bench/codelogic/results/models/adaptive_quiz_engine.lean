import SpecKit

/-!
# adaptive_quiz_engine: `determine_student_progression` as rules

Python source: ../model.py. Each `return`/branch of the Python that decides
something is a rule named after it. Every condition the code tests is
computed in `facts` (as given facts), because `neg` only sees given facts.

Notes on arithmetic: Python `a * 100 // b` with `b > 0` is floor division,
which is what Lean's `Int` `/` is for a positive divisor.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

/-- `difficulty` is 1..4 (EASY..EXPERT). `result` is "correct", "incorrect",
"partial" or "timeout". `confidence` is `current_confidence` (0-100 score);
`conf_level` is the self-reported `confidence_level`. -/
structure Input where
  difficulty : Int
  streak : Int
  total : Int
  correct : Int
  confidence : Int
  rt : Int
  avg : Int
  result : String
  conf_level : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  let r ← getStr j "result"
  unless ["correct", "incorrect", "partial", "timeout"].contains r do throw s!"bad result {r}"
  let d ← getInt j "difficulty"
  unless 1 ≤ d && d ≤ 4 do throw s!"bad difficulty {d}"
  pure { difficulty := d, streak := ← getInt j "streak", total := ← getInt j "total",
         correct := ← getInt j "correct", confidence := ← getInt j "confidence",
         rt := ← getInt j "rt", avg := ← getInt j "avg", result := r,
         conf_level := ← getInt j "conf_level" }

def Input.toJson (i : Input) : Json := Json.mkObj [("difficulty", i.difficulty), ("streak", i.streak),
  ("total", i.total), ("correct", i.correct), ("confidence", i.confidence), ("rt", i.rt), ("avg", i.avg),
  ("result", i.result), ("conf_level", i.conf_level)]

/-! ### Conditions, as plain functions (shared by `facts` and `direct`) -/

def deadZone (i : Input) : Bool :=
  5 ≤ i.total && i.total ≤ 7 && 2 ≤ i.correct && i.correct ≤ 3 && i.streak == 0
def badData (i : Input) : Bool := i.correct > i.total || i.streak < 0
def invalid (i : Input) : Bool := deadZone i || badData i
def emergencyCond (i : Input) : Bool :=
  i.total ≥ 10 && (i.correct * 100 / i.total < 20 || i.confidence < 15)

def baseChange (i : Input) : Int :=
  if i.result == "correct" then (if i.conf_level ≥ 8 then 5 else 3)
  else if i.result == "partial" then 1
  else if i.result == "incorrect" then (if i.conf_level ≤ 3 then -2 else -4)
  else -6

def clamp (x : Int) : Int := max 0 (min 100 x)
def newConfidence (i : Input) : Int := clamp (i.confidence + baseChange i)
def newCorrect (i : Input) : Int := if i.result == "correct" || i.result == "partial" then i.correct + 1 else i.correct
def newTotal (i : Input) : Int := i.total + 1

def incCond (i : Input) : Bool :=
  i.result == "correct" && i.streak ≥ 3 && i.rt < i.avg * 80 / 100 && i.conf_level ≥ 7
def decCond (i : Input) : Bool :=
  (i.result == "incorrect" && i.streak == 0 && i.rt > i.avg * 150 / 100) || i.result == "timeout"

-- the four quorum conditions (the streak passed to the check is always 0)
def q1 (i : Input) : Bool := newTotal i ≥ 5 && newCorrect i * 100 / newTotal i < 40
def q2 (i : Input) : Bool := newTotal i ≥ 5            -- streak == 0 is always true here
def q3 (i : Input) : Bool := newConfidence i < 30
def q4 (i : Input) : Bool := newTotal i ≥ 8 && newCorrect i * 100 / newTotal i < 25

def facts (i : Input) : List Fact :=
  when (deadZone i) (fact "dead_zone") ++
  when (badData i) (fact "bad_data") ++
  when (invalid i) (fact "invalid") ++
  when (emergencyCond i) (fact "emergency_cond") ++
  [fact "cur" [toString i.difficulty]] ++
  [fact "up" ["1", "2"], fact "up" ["2", "3"], fact "up" ["3", "4"], fact "up" ["4", "4"],
   fact "down" ["1", "1"], fact "down" ["2", "1"], fact "down" ["3", "2"], fact "down" ["4", "3"]] ++
  when (i.result == "correct") (fact "res_correct") ++
  when (i.result == "partial") (fact "res_partial") ++
  when (i.result == "incorrect") (fact "res_incorrect") ++
  when (i.result == "timeout") (fact "res_timeout") ++
  when (i.conf_level ≥ 8) (fact "cl_ge8") ++
  when (i.conf_level ≤ 3) (fact "cl_le3") ++
  when (i.conf_level ≥ 7) (fact "cl_ge7") ++
  when (i.streak ≥ 3) (fact "streak_ge3") ++
  when (i.streak == 0) (fact "streak_0") ++
  when (i.rt < i.avg * 80 / 100) (fact "fast") ++
  when (i.rt > i.avg * 150 / 100) (fact "slow") ++
  when (incCond i) (fact "inc_cond") ++
  when (decCond i) (fact "dec_cond") ++
  when (q1 i) (fact "q1") ++ when (q2 i) (fact "q2") ++
  when (q3 i) (fact "q3") ++ when (q4 i) (fact "q4")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

private def nrm := [atom "invalid", atom "emergency_cond"]  -- not used as neg: see below

/-- Rules. "Normal path" rules are guarded by `neg invalid, emergency_cond`
(both are given facts). -/
def rules : List Rule :=
  let normal := [atom "invalid", atom "emergency_cond"]
  let q (a b : String) (n : String) : Rule :=
    { name := s!"line 'intervention': quorum {n} (>= 2 of 4 conditions)", head := atom "intervention",
      body := [atom a, atom b], neg := normal }
  [
  -- validity gate
  { name := "invalid branch: new difficulty Easy", head := atom "new_difficulty" [c "1"], body := [atom "invalid"] },
  { name := "invalid branch: intervention needed", head := atom "intervention", body := [atom "invalid"] },
  { name := "invalid branch: confidence change 0", head := atom "confidence_change" [c "0"], body := [atom "invalid"] },
  -- emergency branch
  { name := "emergency branch: new difficulty Easy", head := atom "new_difficulty" [c "1"],
    body := [atom "emergency_cond"], neg := [atom "invalid"] },
  { name := "emergency branch: intervention needed", head := atom "intervention",
    body := [atom "emergency_cond"], neg := [atom "invalid"] },
  { name := "emergency branch: confidence change +20", head := atom "confidence_change" [c "20"],
    body := [atom "emergency_cond"], neg := [atom "invalid"] },
  { name := "emergency branch: emergency_reset = True", head := atom "emergency_reset",
    body := [atom "emergency_cond"], neg := [atom "invalid"] },
  { name := "emergency branch: valid_progression = True", head := atom "valid_progression",
    body := [atom "emergency_cond"], neg := [atom "invalid"] },
  -- normal path
  { name := "normal: valid_progression = True", head := atom "valid_progression", body := [], neg := [atom "invalid"] },
  { name := "_base_confidence_change: correct, level >= 8 -> +5", head := atom "confidence_change" [c "5"],
    body := [atom "res_correct", atom "cl_ge8"], neg := normal },
  { name := "_base_confidence_change: correct, level < 8 -> +3", head := atom "confidence_change" [c "3"],
    body := [atom "res_correct"], neg := normal ++ [atom "cl_ge8"] },
  { name := "_base_confidence_change: partial -> +1", head := atom "confidence_change" [c "1"],
    body := [atom "res_partial"], neg := normal },
  { name := "_base_confidence_change: incorrect, level <= 3 -> -2", head := atom "confidence_change" [c "-2"],
    body := [atom "res_incorrect", atom "cl_le3"], neg := normal },
  { name := "_base_confidence_change: incorrect, level > 3 -> -4", head := atom "confidence_change" [c "-4"],
    body := [atom "res_incorrect"], neg := normal ++ [atom "cl_le3"] },
  { name := "_base_confidence_change: timeout -> -6", head := atom "confidence_change" [c "-6"],
    body := [atom "res_timeout"], neg := normal },
  { name := "_should_increase_difficulty: raise one level (cap Expert)", head := atom "new_difficulty" [v "E"],
    body := [atom "cur" [v "D"], atom "up" [v "D", v "E"], atom "res_correct", atom "streak_ge3", atom "fast", atom "cl_ge7"],
    neg := normal },
  { name := "_should_decrease_difficulty: incorrect, streak 0, slow -> lower one level (floor Easy)",
    head := atom "new_difficulty" [v "E"],
    body := [atom "cur" [v "D"], atom "down" [v "D", v "E"], atom "res_incorrect", atom "streak_0", atom "slow"],
    neg := normal },
  { name := "_should_decrease_difficulty: timeout -> lower one level (floor Easy)",
    head := atom "new_difficulty" [v "E"],
    body := [atom "cur" [v "D"], atom "down" [v "D", v "E"], atom "res_timeout"], neg := normal },
  { name := "difficulty unchanged (no increase/decrease condition)", head := atom "new_difficulty" [v "D"],
    body := [atom "cur" [v "D"]], neg := normal ++ [atom "inc_cond", atom "dec_cond"] },
  q "q1" "q2" "q1+q2", q "q1" "q3" "q1+q3", q "q1" "q4" "q1+q4",
  q "q2" "q3" "q2+q3", q "q2" "q4" "q2+q4", q "q3" "q4" "q3+q4"
  ]

def templates : Templates := [
  ("dead_zone", "5-7 answered, 2-3 correct, streak 0 (dead zone)"),
  ("bad_data", "correct > total or streak < 0"),
  ("invalid", "the state is invalid (dead zone or bad data)"),
  ("emergency_cond", "10+ answered and (correct% < 20 or confidence < 15)"),
  ("cur", "current difficulty is {0}"), ("up", "one up from {0} is {1}"), ("down", "one down from {0} is {1}"),
  ("res_correct", "the answer is correct"), ("res_partial", "the answer is partial"),
  ("res_incorrect", "the answer is incorrect"), ("res_timeout", "the answer timed out"),
  ("cl_ge8", "self-reported level >= 8"), ("cl_le3", "self-reported level <= 3"), ("cl_ge7", "self-reported level >= 7"),
  ("streak_ge3", "streak >= 3"), ("streak_0", "streak is 0"),
  ("fast", "response time < 80% of average"), ("slow", "response time > 150% of average"),
  ("inc_cond", "the increase condition holds"), ("dec_cond", "the decrease condition holds"),
  ("q1", "after this answer: >= 5 answered and correct% < 40"),
  ("q2", "after this answer: >= 5 answered (streak is passed as 0)"),
  ("q3", "new confidence < 30"),
  ("q4", "after this answer: >= 8 answered and correct% < 25"),
  ("new_difficulty", "the new difficulty is {0} (1=Easy..4=Expert)"),
  ("intervention", "intervention is needed"), ("confidence_change", "the confidence change is {0}"),
  ("valid_progression", "valid_progression is True"), ("emergency_reset", "emergency_reset is True")]

def decisionPreds : List String := ["new_difficulty", "intervention", "confidence_change", "valid_progression", "emergency_reset"]

def model : SpecModel := { encode, rules, templates, decisions := decisionPreds }

/-- Output of the function. -/
structure Out where
  diff : Int
  interv : Bool
  conf : Int
  valid : Bool
  emerg : Bool
deriving Repr, DecidableEq

/-- The same function, written directly. -/
def direct (i : Input) : Out :=
  if invalid i then ⟨1, true, 0, false, false⟩
  else if emergencyCond i then ⟨1, true, 20, true, true⟩
  else
    let nd := if incCond i then min 4 (i.difficulty + 1)
              else if decCond i then max 1 (i.difficulty - 1) else i.difficulty
    let cnt := [q1 i, q2 i, q3 i, q4 i].countP id
    ⟨nd, decide (cnt ≥ 2), baseChange i, true, false⟩

/-! ### Theorems -/

/-- Q3: whenever the output says emergency reset, difficulty is Easy and intervention is on. -/
theorem emergency_sets_easy_and_intervention (i : Input) :
    (direct i).emerg = true → (direct i).diff = 1 ∧ (direct i).interv = true := by
  unfold direct
  split <;> simp_all
  split <;> simp_all

/-- The reset can only be reached from a valid state. -/
theorem emergency_implies_valid (i : Input) : (direct i).emerg = true → invalid i = false ∧ emergencyCond i = true := by
  unfold direct
  split <;> simp_all
  split <;> simp_all

/-- Converse: a valid state meeting the emergency condition always resets. -/
theorem emergency_cond_resets (i : Input) : invalid i = false → emergencyCond i = true → (direct i).emerg = true := by
  intro h1 h2; unfold direct; simp [h1, h2]

/-- The emergency condition does not look at the streak, so with `streak ≥ 3`
the reset fires exactly when the state is valid and the condition holds. -/
theorem streak3_emergency_iff (i : Input) (hs : i.streak ≥ 3) :
    (direct i).emerg = true ↔
      (i.correct ≤ i.total ∧ i.total ≥ 10 ∧ (i.correct * 100 / i.total < 20 ∨ i.confidence < 15)) := by
  have hd : deadZone i = false := by simp [deadZone]; omega
  have hb : badData i = (decide (i.correct > i.total)) := by simp [badData]; omega
  unfold direct invalid emergencyCond
  simp only [hd, hb, Bool.false_or]
  by_cases h1 : i.correct > i.total
  · simp [h1]; omega
  · by_cases h2 : i.total ≥ 10
    · by_cases h3 : (i.correct * 100 / i.total < 20 ∨ i.confidence < 15)
      · simp [h1, h2, h3]; omega
      · simp [h1, h2, h3]
    · simp [h1, h2]

/-- Witness: streak 3 and an emergency reset, with data that is internally consistent
(3 correct in a row out of 16 = 18%). -/
theorem streak3_reset_witness :
    (direct ⟨2, 3, 16, 3, 50, 10, 10, "correct", 5⟩).emerg = true := by decide

/-- Even a perfect-looking streak with high confidence resets when confidence < 15. -/
theorem streak3_reset_low_confidence :
    (direct ⟨3, 5, 10, 8, 14, 10, 10, "correct", 9⟩).emerg = true := by decide

/-- The invalid branch also forces Easy + intervention but does NOT set `emergency_reset`. -/
theorem invalid_masks_emergency (i : Input) (h : invalid i = true) :
    (direct i).diff = 1 ∧ (direct i).interv = true ∧ (direct i).emerg = false := by
  unfold direct; simp [h]

/-- Counter-case: a state that meets the emergency condition but reports no reset
(because bad data is checked first). -/
theorem emergency_cond_without_reset :
    emergencyCond ⟨2, -1, 12, 1, 80, 10, 10, "correct", 5⟩ = true ∧
    (direct ⟨2, -1, 12, 1, 80, 10, 10, "correct", 5⟩).emerg = false := by decide

/-- Dead-zone states never meet the emergency condition (no overlap). -/
theorem dead_zone_not_emergency (i : Input) (h : deadZone i = true) : emergencyCond i = false := by
  simp [deadZone] at h; simp [emergencyCond]; omega

/-- Q2, consistent data only (a streak cannot exceed the number correct): with
`streak ≥ 3` the percentage route to a reset needs at least 16 answered
(3/15 = 20% is not < 20), and the confidence route needs 10 answered. -/
theorem streak3_consistent_reset_needs (i : Input) (hs : i.streak ≥ 3) (hc : i.streak ≤ i.correct)
    (h : (direct i).emerg = true) :
    (i.total ≥ 16 ∧ i.correct * 100 / i.total < 20) ∨ (i.total ≥ 10 ∧ i.confidence < 15) := by
  have := (streak3_emergency_iff i hs).1 h
  obtain ⟨h1, h2, h3⟩ := this
  rcases h3 with h3 | h3
  · left
    have hpos : 0 < i.total := by omega
    have : i.correct * 100 < 20 * i.total := by
      have := (Int.ediv_lt_iff_lt_mul hpos).1 h3
      omega
    exact ⟨by omega, h3⟩
  · right; exact ⟨h2, h3⟩

/-- Reset is independent of the answer itself (result, timing, self-reported level, difficulty). -/
theorem reset_ignores_answer (i : Input) (r : String) (rt avg l d : Int) :
    (direct i).emerg = (direct { i with result := r, rt := rt, avg := avg, conf_level := l, difficulty := d }).emerg := by
  simp [direct, invalid, deadZone, badData, emergencyCond]
  split <;> simp_all <;> split <;> simp_all

/-- On the normal path the 2-of-4 quorum collapses: `streak == 0` is always true for the
check (0 is passed), and q4 implies q1, so intervention ⇔ ≥ 5 answered after this one and
(correct% < 40 or new confidence < 30). -/
theorem normal_intervention_iff (i : Input) (h1 : invalid i = false) (h2 : emergencyCond i = false) :
    (direct i).interv = true ↔
      (i.total ≥ 4 ∧ (newCorrect i * 100 / newTotal i < 40 ∨ newConfidence i < 30)) := by
  have hn : newTotal i = i.total + 1 := rfl
  unfold direct
  simp only [h1, h2]
  simp [q1, q2, q3, q4, List.countP_cons, hn]
  (repeat' split) <;> omega
