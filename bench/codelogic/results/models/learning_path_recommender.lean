import SpecKit

/-!
# learning_path_recommender as rules

Models `determine_module_recommendation` in `model.py`. Difficulty and goal
priority are strings ("beginner".."expert", "low"/"medium"/"high").

Order of the Python branches:
1. dead zone (threshold-5 ≤ competency ≤ threshold+5) → deferred
2. competency < threshold → excluded
3. high priority, competency ≥ 30, style mismatch → recommended
4. score = 1 (prereq, always true here) + style + goal_relevant + engagement;
   ≥3 recommended, ==2 deferred, else excluded.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  difficulty : String
  style : Bool
  competency : Int
  engagement : Bool
  priority : String
  aligned : Bool
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { difficulty := ← getStr j "difficulty", style := ← getBool j "style_matches",
         competency := ← getInt j "competency_level", engagement := ← getBool j "engagement_good",
         priority := ← getStr j "goal_priority", aligned := ← getBool j "goal_aligned" }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("difficulty", i.difficulty), ("style_matches", i.style), ("competency_level", i.competency),
    ("engagement_good", i.engagement), ("goal_priority", i.priority), ("goal_aligned", i.aligned)]

def threshold (d : String) : Int :=
  if d == "beginner" then 40 else if d == "intermediate" then 60 else if d == "advanced" then 70 else 80

def relevance (p : String) : Nat :=
  if p == "high" then 3 else if p == "medium" then 2 else 1

def b2n (b : Bool) : Nat := if b then 1 else 0

def deadZone (i : Input) : Bool :=
  decide (threshold i.difficulty - 5 ≤ i.competency) && decide (i.competency ≤ threshold i.difficulty + 5)
def prereq (i : Input) : Bool := decide (i.competency ≥ threshold i.difficulty)
def override (i : Input) : Bool := i.priority == "high" && decide (i.competency ≥ 30) && !i.style
def goalRelevant (i : Input) : Bool := i.aligned && decide (relevance i.priority ≥ 2)
def score (i : Input) : Nat := b2n (prereq i) + b2n i.style + b2n (goalRelevant i) + b2n i.engagement

def facts (i : Input) : List Fact :=
  when (deadZone i) (fact "dead_zone") ++
  when (prereq i) (fact "prereq_met") ++
  when (override i) (fact "override") ++
  when (score i ≥ 3) (fact "score_3plus") ++
  when (score i == 2) (fact "score_2") ++
  when (score i < 2) (fact "score_low")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 1: dead zone defers", head := atom "deferred", body := [atom "dead_zone"] },
  { name := "line 2: prerequisite not met excludes", head := atom "excluded", body := [],
    neg := [atom "dead_zone", atom "prereq_met"] },
  { name := "line 3: high-priority override recommends", head := atom "recommended",
    body := [atom "prereq_met", atom "override"], neg := [atom "dead_zone"] },
  { name := "line 4: score >= 3 recommends", head := atom "recommended",
    body := [atom "prereq_met", atom "score_3plus"], neg := [atom "dead_zone", atom "override"] },
  { name := "line 4: score == 2 defers", head := atom "deferred",
    body := [atom "prereq_met", atom "score_2"], neg := [atom "dead_zone", atom "override"] },
  { name := "line 4: score < 2 excludes", head := atom "excluded",
    body := [atom "prereq_met", atom "score_low"], neg := [atom "dead_zone", atom "override"] }
]

def templates : Templates := [("dead_zone", "competency is within ±5 of the difficulty threshold"),
  ("prereq_met", "competency is at or above the difficulty threshold"),
  ("override", "goal is high priority, competency ≥ 30 and style does not match"),
  ("score_3plus", "quorum score is 3 or more"), ("score_2", "quorum score is exactly 2"),
  ("score_low", "quorum score is below 2"),
  ("recommended", "the module is recommended"), ("deferred", "the module is deferred"),
  ("excluded", "the module is excluded")]

def model : SpecModel := { encode, rules, templates, decisions := ["recommended", "deferred", "excluded"] }

/-- The same function, written directly. 0 = recommended, 1 = deferred, 2 = excluded. -/
def direct (i : Input) : String :=
  if deadZone i then "deferred"
  else if !prereq i then "excluded"
  else if override i then "recommended"
  else if score i ≥ 3 then "recommended"
  else if score i ≥ 2 then "deferred"
  else "excluded"

/-- Q2: an expert module is never recommended below 80. -/
theorem expert_never_below_80 (i : Input) (h : i.difficulty = "expert") (hc : i.competency < 80) :
    direct i ≠ "recommended" := by
  have ht : threshold i.difficulty = 80 := by simp [threshold, h]
  unfold direct deadZone prereq
  rw [ht]
  split
  · simp
  · split
    · simp
    · simp_all

/-- Q3: in the dead zone the result is always deferred, for every difficulty. -/
theorem dead_zone_always_deferred (i : Input) (h : deadZone i = true) : direct i = "deferred" := by
  unfold direct; simp [h]

theorem dead_zone_never_recommended (i : Input) (h : deadZone i = true) : direct i ≠ "recommended" := by
  rw [dead_zone_always_deferred i h]; simp

/-- Any recommendation implies competency at or above the threshold, outside the dead zone. -/
theorem recommended_implies_prereq (i : Input) (h : direct i = "recommended") :
    prereq i = true ∧ deadZone i = false := by
  unfold direct at h
  by_cases d : deadZone i = true
  · simp [d] at h
  · by_cases p : prereq i = true
    · simp_all
    · simp [d, p] at h
      all_goals simp_all
