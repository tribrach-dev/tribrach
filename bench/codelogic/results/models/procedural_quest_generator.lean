import SpecKit

/-!
# procedural_quest_generator: determine_quest_availability as rules

Line numbers in rule names refer to `../model.py`.

Decisions are the five availability states. Faction override branches derive
`ov_full` / `ov_cond` (the two override results that need more checks); the rest
decide directly.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  faction : String      -- alliance | neutral | rival | hostile
  qtype : String        -- main | side | fetch | combat | puzzle
  cls : String          -- warrior | mage | rogue | cleric
  level : Int
  rep : Int
  diff : Int
  prereq : Bool
  cnt : Int             -- completed_faction_quests
  gold : Int
  hour : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { faction := ← getStr j "faction", qtype := ← getStr j "qtype", cls := ← getStr j "cls",
         level := ← getInt j "level", rep := ← getInt j "rep", diff := ← getInt j "diff",
         prereq := ← getBool j "prereq", cnt := ← getInt j "cnt", gold := ← getInt j "gold",
         hour := ← getInt j "hour" }

def Input.toJson (i : Input) : Json := Json.mkObj
  [("faction", i.faction), ("qtype", i.qtype), ("cls", i.cls), ("level", i.level), ("rep", i.rep),
   ("diff", i.diff), ("prereq", i.prereq), ("cnt", i.cnt), ("gold", i.gold), ("hour", i.hour)]

/-! ## Helpers mirroring the Python helpers -/

/-- `_faction_reputation_threshold` with base 60 (the only base used). -/
def repThreshold (f q : String) (b : Int) : Int :=
  if f == "alliance" then
    (if q == "main" then b / 2 else if q == "side" then b else if q == "combat" then (b * 3) / 2 else b)
  else if f == "rival" then
    (if q == "main" then b * 2 else if q == "combat" then b / 2 else if q == "puzzle" then (b * 3) / 2 else b)
  else if f == "hostile" then
    (if q == "fetch" then b * 3 else b * 4)
  else b

/-- `_calculate_reputation_cost` -/
def repCost (f q : String) (b lvl : Int) : Int :=
  let adjusted := repThreshold f q b - lvl / 5
  if adjusted ≤ 2 then 100 else adjusted

/-- `_class_appropriate_difficulty` -/
def diffOk (c q : String) (d : Int) : Bool :=
  if c == "warrior" then
    (if q == "combat" then d ≤ 10 else if q == "puzzle" then d ≤ 3 else d ≤ 6)
  else if c == "mage" then
    (if q == "puzzle" then d ≤ 10 else if q == "main" then d ≤ 8 else if q == "combat" then d ≤ 5 else d ≤ 6)
  else if c == "rogue" then
    (if q == "fetch" then d ≤ 10 else if q == "side" then d ≤ 8 else if q == "main" then d ≤ 6 else d ≤ 6)
  else if c == "cleric" then
    (if q == "combat" then d ≤ 5 else d ≤ 7)
  else d ≤ 6

def timeOk (q : String) (h : Int) : Bool :=
  if q == "puzzle" || q == "main" then true else h ≥ 20 || h ≤ 4

/-- `_check_quest_unlock_quorum` -/
def quorum (i : Input) : Bool :=
  let repSuff := decide (i.rep ≥ repCost i.faction i.qtype 60 i.level)
  let fw : Int := if i.faction == "alliance" then 2 else if i.faction == "neutral" then 1
    else if i.faction == "rival" then 0 else -1
  let total : Int := (if i.prereq then 2 else 0) + (if repSuff then 2 else 0)
    + (if diffOk i.cls i.qtype i.diff then 1 else 0) + (if decide (i.gold ≥ 50) then 1 else 0)
    + (if timeOk i.qtype i.hour then 1 else 0) + fw
  decide (total ≥ 5)

def overflow (i : Input) : Bool :=
  (85 ≤ i.rep && i.rep ≤ 95) && (4 ≤ i.level && i.level ≤ 6) && (8 ≤ i.cnt && i.cnt ≤ 12)

/-! ## Facts -/

def facts (i : Input) : List Fact :=
  when (i.faction == "alliance") (fact "alliance") ++
  when (i.faction == "neutral") (fact "neutral") ++
  when (i.faction == "rival") (fact "rival") ++
  when (i.faction == "hostile") (fact "hostile") ++
  when (i.qtype == "main") (fact "main") ++
  when (i.qtype == "side") (fact "side") ++
  when (i.qtype == "fetch") (fact "fetch") ++
  when (i.qtype == "combat") (fact "combat") ++
  when (i.qtype == "puzzle") (fact "puzzle") ++
  when (i.qtype != "combat") (fact "noncombat") ++
  when (i.cls == "warrior") (fact "warrior") ++
  when (i.cls == "mage") (fact "mage") ++
  when (i.cls == "rogue") (fact "rogue") ++
  when (i.cls == "cleric") (fact "cleric") ++
  when (i.cls == "rogue" && (i.qtype == "main" || i.qtype == "side")) (fact "rogue_main_or_side") ++
  when (overflow i) (fact "overflow") ++
  when (i.cnt < 3) (fact "neutral_unproven") ++
  when (i.rep ≥ 80 && i.cnt ≥ 5) (fact "rival_trusted") ++
  when (i.cnt ≥ 10 && i.rep ≥ 90) (fact "empire_extreme") ++
  when (i.level < 8) (fact "low_level") ++
  when (i.gold ≥ i.diff * 50) (fact "gold_for_difficulty") ++
  when (diffOk i.cls i.qtype i.diff) (fact "difficulty_ok") ++
  when (quorum i) (fact "quorum")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

/-! ## Rules -/

def nb : List Atom := [atom "overflow"]

def rules : List Rule := [
  { name := "line 259: reputation overflow dead zone blocks", head := atom "permanently_blocked",
    body := [atom "overflow"] },
  -- Hostile Empire (lines 197-210)
  { name := "line 210: empire without 10 quests and rep 90 blocks", head := atom "permanently_blocked",
    body := [atom "hostile"], neg := [atom "overflow", atom "empire_extreme"] },
  { name := "line 203: empire blocks FetchQuests", head := atom "permanently_blocked",
    body := [atom "hostile", atom "empire_extreme", atom "fetch"], neg := [atom "overflow"] },
  { name := "line 206: empire puzzle below level 8 is locked", head := atom "temporarily_locked",
    body := [atom "hostile", atom "empire_extreme", atom "puzzle", atom "low_level"], neg := [atom "overflow"] },
  { name := "line 208: empire hidden questline (main)", head := atom "hidden_questline",
    body := [atom "hostile", atom "empire_extreme", atom "main"], neg := [atom "overflow"] },
  { name := "line 208: empire hidden questline (side)", head := atom "hidden_questline",
    body := [atom "hostile", atom "empire_extreme", atom "side"], neg := [atom "overflow"] },
  { name := "line 208: empire hidden questline (combat)", head := atom "hidden_questline",
    body := [atom "hostile", atom "empire_extreme", atom "combat"], neg := [atom "overflow"] },
  { name := "line 208: empire hidden questline (puzzle, level 8+)", head := atom "hidden_questline",
    body := [atom "hostile", atom "empire_extreme", atom "puzzle"], neg := [atom "overflow", atom "low_level"] },
  -- Rival Faction (lines 177-195)
  { name := "line 195: rival without rep 80 and 5 quests is locked", head := atom "temporarily_locked",
    body := [atom "rival"], neg := [atom "overflow", atom "rival_trusted"] },
  { name := "line 183: rival never trusts warriors", head := atom "permanently_blocked",
    body := [atom "rival", atom "rival_trusted", atom "warrior"], neg := [atom "overflow"] },
  { name := "line 188: rival hidden questline for rogue main/side", head := atom "hidden_questline",
    body := [atom "rival", atom "rival_trusted", atom "rogue_main_or_side"], neg := [atom "overflow"] },
  { name := "line 191: rival conditional (mage, non-combat)", head := atom "ov_cond",
    body := [atom "rival", atom "rival_trusted", atom "mage", atom "noncombat"], neg := [atom "overflow"] },
  { name := "line 191: rival conditional (cleric, non-combat)", head := atom "ov_cond",
    body := [atom "rival", atom "rival_trusted", atom "cleric", atom "noncombat"], neg := [atom "overflow"] },
  { name := "line 191: rival conditional (rogue, fetch/puzzle)", head := atom "ov_cond",
    body := [atom "rival", atom "rival_trusted", atom "rogue", atom "noncombat"],
    neg := [atom "overflow", atom "rogue_main_or_side"] },
  { name := "line 193: rival combat quest is locked", head := atom "temporarily_locked",
    body := [atom "rival", atom "rival_trusted", atom "combat"], neg := [atom "overflow", atom "warrior"] },
  { name := "line 284: conditional unlock, gold covers 50 x difficulty", head := atom "conditional_unlock",
    body := [atom "ov_cond", atom "gold_for_difficulty"] },
  { name := "line 287: conditional unlock, gold short", head := atom "temporarily_locked",
    body := [atom "ov_cond"], neg := [atom "gold_for_difficulty"] },
  -- Neutral Guild and Player Alliance (lines 166-175)
  { name := "line 168: alliance always allows", head := atom "ov_full",
    body := [atom "alliance"], neg := [atom "overflow"] },
  { name := "line 175: neutral allows non-main quests", head := atom "ov_full",
    body := [atom "neutral"], neg := [atom "overflow", atom "main"] },
  { name := "line 175: neutral allows main quest after 3 quests", head := atom "ov_full",
    body := [atom "neutral", atom "main"], neg := [atom "overflow", atom "neutral_unproven"] },
  { name := "line 173: neutral main quest needs 3 quests", head := atom "temporarily_locked",
    body := [atom "neutral", atom "main", atom "neutral_unproven"], neg := [atom "overflow"] },
  -- Fully available branch (lines 288-317)
  { name := "line 295: difficulty too high for class", head := atom "temporarily_locked",
    body := [atom "ov_full"], neg := [atom "difficulty_ok"] },
  { name := "line 316: quorum met", head := atom "fully_available",
    body := [atom "ov_full", atom "difficulty_ok", atom "quorum"] },
  { name := "line 319: quorum not met", head := atom "temporarily_locked",
    body := [atom "ov_full", atom "difficulty_ok"], neg := [atom "quorum"] }
]

def templates : Templates := [
  ("alliance", "the faction is Player Alliance"), ("neutral", "the faction is Neutral Guild"),
  ("rival", "the faction is Rival Faction"), ("hostile", "the faction is Hostile Empire"),
  ("main", "the quest is a main story"), ("side", "the quest is a side quest"),
  ("fetch", "the quest is a fetch quest"), ("combat", "the quest is a combat encounter"),
  ("puzzle", "the quest is a puzzle quest"), ("noncombat", "the quest is not a combat encounter"),
  ("warrior", "the player is a Warrior"), ("mage", "the player is a Mage"),
  ("rogue", "the player is a Rogue"), ("cleric", "the player is a Cleric"),
  ("rogue_main_or_side", "a Rogue on a main or side quest"),
  ("overflow", "reputation 85-95, level 4-6 and 8-12 faction quests (overflow dead zone)"),
  ("neutral_unproven", "fewer than 3 faction quests completed"),
  ("rival_trusted", "reputation is 80+ and 5+ faction quests are completed"),
  ("empire_extreme", "10+ faction quests completed and reputation 90+"),
  ("low_level", "player level is below 8"),
  ("gold_for_difficulty", "gold covers 50 x quest difficulty"),
  ("difficulty_ok", "the difficulty suits the class"),
  ("quorum", "the weighted quorum reaches 5"),
  ("ov_cond", "the faction override says conditional unlock"),
  ("ov_full", "the faction override says fully available (more checks follow)"),
  ("permanently_blocked", "the quest is permanently blocked"),
  ("temporarily_locked", "the quest is temporarily locked"),
  ("hidden_questline", "the quest is a hidden questline"),
  ("conditional_unlock", "the quest is a conditional unlock"),
  ("fully_available", "the quest is fully available")]

def decisionList : List String := ["fully_available", "conditional_unlock", "hidden_questline", "temporarily_locked", "permanently_blocked"]

def model : SpecModel := { encode, rules, templates, decisions := decisionList }

/-- The same function, written directly (decision name). -/
def direct (i : Input) : String :=
  if overflow i then "permanently_blocked"
  else
    let full : Bool → String := fun _ =>
      if !diffOk i.cls i.qtype i.diff then "temporarily_locked"
      else if quorum i then "fully_available" else "temporarily_locked"
    if i.faction == "alliance" then full true
    else if i.faction == "neutral" then
      (if i.qtype == "main" && i.cnt < 3 then "temporarily_locked" else full true)
    else if i.faction == "rival" then
      (if i.rep ≥ 80 && i.cnt ≥ 5 then
        (if i.cls == "warrior" then "permanently_blocked"
         else if i.cls == "rogue" && (i.qtype == "main" || i.qtype == "side") then "hidden_questline"
         else if i.qtype != "combat" then
           (if i.gold ≥ i.diff * 50 then "conditional_unlock" else "temporarily_locked")
         else "temporarily_locked")
       else "temporarily_locked")
    else
      (if i.cnt ≥ 10 && i.rep ≥ 90 then
        (if i.qtype == "fetch" then "permanently_blocked"
         else if i.qtype == "puzzle" && i.level < 8 then "temporarily_locked"
         else "hidden_questline")
       else "permanently_blocked")

/-! ## Theorems (about `direct`, which is checked against the Python and the rules) -/

/-- Q2: a Hostile Empire fetch quest is always permanently blocked, whatever else holds. -/
theorem hostile_fetch_blocked (i : Input) (hf : i.faction = "hostile") (hq : i.qtype = "fetch") :
    direct i = "permanently_blocked" := by
  unfold direct
  simp [hf, hq]

/-- Q2: Hostile Empire never gives fully available or conditional unlock. -/
theorem hostile_never_full_or_cond (i : Input) (hf : i.faction = "hostile") :
    direct i ≠ "fully_available" ∧ direct i ≠ "conditional_unlock" := by
  unfold direct
  simp [hf]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp_all

/-- Q2/Q3: for Hostile Empire a hidden questline happens exactly when: outside the overflow zone,
    10+ quests, rep 90+, not a fetch quest, and (for puzzle quests) level 8+. -/
theorem hostile_hidden_iff (i : Input) (hf : i.faction = "hostile") :
    direct i = "hidden_questline" ↔
      (overflow i = false ∧ i.cnt ≥ 10 ∧ i.rep ≥ 90 ∧ i.qtype ≠ "fetch" ∧
        (i.qtype = "puzzle" → i.level ≥ 8)) := by
  unfold direct
  simp [hf]
  by_cases ho : overflow i = true
  · simp [ho]
  · simp [ho]
    by_cases ha : 10 ≤ i.cnt <;> by_cases hb : 90 ≤ i.rep <;> by_cases h2 : i.qtype = "fetch" <;>
      by_cases h3 : i.qtype = "puzzle" <;> by_cases h4 : i.level < 8 <;>
      simp [ha, hb, h2, h3, h4] <;> omega

/-- Q3: with rep 90 and 10+ quests, a non-fetch hostile quest is hidden exactly when it is outside the
    dead zone (level 4-6 with 10-12 quests) and, for puzzles, level is 8+. -/
theorem hostile_90_hidden_iff (i : Input) (hf : i.faction = "hostile") (hr : i.rep = 90)
    (hc : 10 ≤ i.cnt) (hq : i.qtype ≠ "fetch") :
    direct i = "hidden_questline" ↔
      (¬ (4 ≤ i.level ∧ i.level ≤ 6 ∧ i.cnt ≤ 12) ∧ (i.qtype = "puzzle" → 8 ≤ i.level)) := by
  rw [hostile_hidden_iff i hf]
  simp only [overflow, hr, hc]
  simp [hq]
  omega

/-- Q3: the overflow dead zone (rep 90, level 4-6, 10-12 quests) blocks every hostile quest. -/
theorem hostile_overflow_blocks (i : Input) (hr : i.rep = 90)
    (hc : 10 ≤ i.cnt ∧ i.cnt ≤ 12) (hl : 4 ≤ i.level ∧ i.level ≤ 6) :
    direct i = "permanently_blocked" := by
  have h : overflow i = true := by
    simp [overflow, hr]; omega
  simp [direct, h]

/-- Q3: a hostile puzzle quest below level 8 outside the dead zone is only temporarily locked. -/
theorem hostile_puzzle_low_level_locked (i : Input) (hf : i.faction = "hostile") (hr : 90 ≤ i.rep)
    (hc : 10 ≤ i.cnt) (hq : i.qtype = "puzzle") (hl : i.level < 8) (ho : overflow i = false) :
    direct i = "temporarily_locked" := by
  unfold direct
  simp [hf, hq, ho, hr, hc, hl]
