import SpecKit

/-!
# procedural_dungeon_generator.determine_room_placement as rules

Python (model.py), in check order:
  1. Boss and existing_combat_count < 3          -> INVALID_SEQUENCE
  2. distance < min_distance(room_type)          -> TOO_CLOSE
  3. Boss and distance > 15                      -> TOO_FAR
  4. existing_room_count >= max_count(type, tier) -> REJECTED
  5. otherwise                                   -> APPROVED
Min distances: entrance 0, combat 2, treasure 3, puzzle 4, secret 5, boss 8.
Max counts: boss 1, secret 2, entrance 1 (any tier); combat 3/5/7/10,
treasure 2/3/4/5, puzzle 1/2/3/4 for easy/medium/hard/extreme.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive RT | entrance | combat | treasure | boss | puzzle | secret
deriving Repr, DecidableEq, Inhabited

inductive DT | easy | medium | hard | extreme
deriving Repr, DecidableEq, Inhabited

def RT.ofString : String → Except String RT
  | "ENTRANCE" => .ok .entrance | "COMBAT" => .ok .combat | "TREASURE" => .ok .treasure
  | "BOSS" => .ok .boss | "PUZZLE" => .ok .puzzle | "SECRET" => .ok .secret
  | s => .error s!"unknown room_type {s}"

def RT.toString : RT → String
  | .entrance => "ENTRANCE" | .combat => "COMBAT" | .treasure => "TREASURE"
  | .boss => "BOSS" | .puzzle => "PUZZLE" | .secret => "SECRET"

def DT.ofString : String → Except String DT
  | "EASY" => .ok .easy | "MEDIUM" => .ok .medium | "HARD" => .ok .hard | "EXTREME" => .ok .extreme
  | s => .error s!"unknown difficulty {s}"

def DT.toString : DT → String
  | .easy => "EASY" | .medium => "MEDIUM" | .hard => "HARD" | .extreme => "EXTREME"

structure Input where
  room : RT
  diff : DT
  distance : Int
  count : Int      -- existing_room_count
  combat : Int     -- existing_combat_count
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { room := ← RT.ofString (← getStr j "room_type"), diff := ← DT.ofString (← getStr j "difficulty"),
         distance := ← getInt j "distance", count := ← getInt j "count", combat := ← getInt j "combat" }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("room_type", i.room.toString), ("difficulty", i.diff.toString),
    ("distance", i.distance), ("count", i.count), ("combat", i.combat)]

def minDist : RT → Int
  | .entrance => 0 | .combat => 2 | .treasure => 3 | .puzzle => 4 | .boss => 8 | .secret => 5

def maxCount : RT → DT → Int
  | .boss, _ => 1 | .secret, _ => 2 | .entrance, _ => 1
  | .combat, .easy => 3 | .combat, .medium => 5 | .combat, .hard => 7 | .combat, .extreme => 10
  | .treasure, .easy => 2 | .treasure, .medium => 3 | .treasure, .hard => 4 | .treasure, .extreme => 5
  | .puzzle, .easy => 1 | .puzzle, .medium => 2 | .puzzle, .hard => 3 | .puzzle, .extreme => 4

def facts (i : Input) : List Fact :=
  when (i.room == .boss) (fact "boss") ++
  when (i.room == .boss && i.combat < 3) (fact "bad_sequence") ++
  when (i.distance < minDist i.room) (fact "close") ++
  when (i.room == .boss && i.distance > 15) (fact "far") ++
  when (i.count ≥ maxCount i.room i.diff) (fact "full")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 'sequence': boss without 3 combat rooms", head := atom "invalid_sequence", body := [atom "bad_sequence"] },
  { name := "line 'close': below the type's minimum distance", head := atom "too_close", body := [atom "close"],
    neg := [atom "bad_sequence"] },
  { name := "line 'far': boss farther than 15", head := atom "too_far", body := [atom "far"],
    neg := [atom "bad_sequence", atom "close"] },
  { name := "line 'count': type already at its maximum", head := atom "rejected", body := [atom "full"],
    neg := [atom "bad_sequence", atom "close", atom "far"] },
  { name := "line 'return': approved", head := atom "approved", body := [],
    neg := [atom "bad_sequence", atom "close", atom "far", atom "full"] }
]

def templates : Templates := [
  ("boss", "the room is a Boss"), ("bad_sequence", "a Boss with fewer than 3 combat rooms placed"),
  ("close", "distance is below the room type's minimum"), ("far", "a Boss is more than 15 from the entrance"),
  ("full", "existing_room_count has reached the maximum for this type and tier"),
  ("invalid_sequence", "placement is INVALID_SEQUENCE"), ("too_close", "placement is TOO_CLOSE"),
  ("too_far", "placement is TOO_FAR"), ("rejected", "placement is REJECTED"), ("approved", "placement is APPROVED")]

def model : SpecModel := { encode, rules, templates, decisions := ["approved", "too_close", "too_far", "invalid_sequence", "rejected"] }

/-- The same function, written directly. -/
def direct (i : Input) : String :=
  if i.room == .boss && i.combat < 3 then "invalid_sequence"
  else if i.distance < minDist i.room then "too_close"
  else if i.room == .boss && i.distance > 15 then "too_far"
  else if i.count ≥ maxCount i.room i.diff then "rejected"
  else "approved"

/-- Q2: a Boss is never approved below distance 8 (for any inputs). -/
theorem boss_approved_far (i : Input) (h : i.room = .boss) (h2 : direct i = "approved") : 8 ≤ i.distance := by
  by_cases hlt : i.distance < 8
  · exfalso
    by_cases hc : i.combat < 3
    · simp [direct, h, hc] at h2
    · simp [direct, h, hc, minDist, hlt] at h2
  · omega

/-- Q2 sharper: below 8, a Boss is always INVALID_SEQUENCE or TOO_CLOSE. -/
theorem boss_near (i : Input) (h : i.room = .boss) (h2 : i.distance < 8) :
    direct i = "invalid_sequence" ∨ direct i = "too_close" := by
  by_cases hc : i.combat < 3
  · left; simp [direct, h, hc]
  · right; simp [direct, h, hc, minDist, h2]

/-- Q3 fails: with distance in [8,15] and combat ≥ 3, a Boss is approved
exactly when existing_room_count < 1. -/
theorem boss_in_range (i : Input) (h : i.room = .boss) (h1 : 8 ≤ i.distance) (h2 : i.distance ≤ 15)
    (h3 : 3 ≤ i.combat) : direct i = (if i.count ≥ 1 then "rejected" else "approved") := by
  have a : ¬ (i.combat < 3) := by omega
  have b : ¬ (i.distance < 8) := by omega
  have c : ¬ (i.distance > 15) := by omega
  simp [direct, h, minDist, maxCount, a, b, c]

/-- Q3 counterexample: existing_room_count = 1 gives REJECTED. -/
theorem boss_in_range_not_always :
    ∃ i : Input, i.room = .boss ∧ 8 ≤ i.distance ∧ i.distance ≤ 15 ∧ 3 ≤ i.combat ∧ direct i ≠ "approved" :=
  ⟨⟨.boss, .easy, 8, 1, 3⟩, rfl, by decide, by decide, by decide, by decide⟩
