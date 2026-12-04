import SpecKit

/-!
# NPC pathfinding validation (`determine_path_validity`) as rules

Python modelled (model.py): terrain is checked first (can_traverse), then the obstacle,
then replanning, and otherwise the path is valid with cost `terrain_cost * path_length // speed`.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Npc | civilian | guard | merchant | warrior | scout
deriving Repr, DecidableEq, Inhabited

inductive Ter | open_ | rough | difficult | water | blocked
deriving Repr, DecidableEq, Inhabited

inductive Obs | static | dynamic | temporary
deriving Repr, DecidableEq, Inhabited

def Npc.parse : String → Except String Npc
  | "civilian" => pure .civilian | "guard" => pure .guard | "merchant" => pure .merchant
  | "warrior" => pure .warrior | "scout" => pure .scout | s => throw s!"bad npc_type {s}"
def Npc.name : Npc → String
  | .civilian => "civilian" | .guard => "guard" | .merchant => "merchant" | .warrior => "warrior" | .scout => "scout"
def Ter.parse : String → Except String Ter
  | "open" => pure .open_ | "rough" => pure .rough | "difficult" => pure .difficult
  | "water" => pure .water | "blocked" => pure .blocked | s => throw s!"bad terrain {s}"
def Ter.name : Ter → String
  | .open_ => "open" | .rough => "rough" | .difficult => "difficult" | .water => "water" | .blocked => "blocked"
def Obs.parse : String → Except String Obs
  | "static" => pure .static | "dynamic" => pure .dynamic | "temporary" => pure .temporary
  | s => throw s!"bad obstacle_type {s}"
def Obs.name : Obs → String
  | .static => "static" | .dynamic => "dynamic" | .temporary => "temporary"

structure Input where
  npc : Npc
  terrain : Ter
  obstacle : Obs
  obstacleDistance : Int
  stuckCount : Int
  lastReplanTime : Int
  currentTime : Int
  pathLength : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { npc := ← Npc.parse (← getStr j "npc_type"), terrain := ← Ter.parse (← getStr j "terrain"),
         obstacle := ← Obs.parse (← getStr j "obstacle_type"),
         obstacleDistance := ← getInt j "obstacle_distance", stuckCount := ← getInt j "stuck_count",
         lastReplanTime := ← getInt j "last_replan_time", currentTime := ← getInt j "current_time",
         pathLength := ← getInt j "path_length" }

def Input.toJson (i : Input) : Json := Json.mkObj
  [("npc_type", i.npc.name), ("terrain", i.terrain.name), ("obstacle_type", i.obstacle.name),
   ("obstacle_distance", i.obstacleDistance), ("stuck_count", i.stuckCount),
   ("last_replan_time", i.lastReplanTime), ("current_time", i.currentTime), ("path_length", i.pathLength)]

def terrainCost : Ter → Int
  | .open_ => 1 | .rough => 2 | .difficult => 4 | .water => 8 | .blocked => 100

def npcSpeed : Npc → Int
  | .civilian => 1 | .guard => 2 | .merchant => 1 | .warrior => 3 | .scout => 4

def canTraverse (n : Npc) (t : Ter) : Bool :=
  if t == .blocked then false
  else if t == .water && (n == .civilian || n == .merchant) then false
  else if t == .difficult && n == .merchant then false
  else true

def obstacleBlocks (o : Obs) (d : Int) : Bool :=
  match o with
  | .static => d ≤ 1
  | .dynamic => d ≤ 2
  | .temporary => d ≤ 1

def needsReplan (stuck last cur : Int) : Bool := stuck ≥ 3 || cur - last ≥ 10

def cost (i : Input) : Int := (terrainCost i.terrain * i.pathLength) / npcSpeed i.npc

def facts (i : Input) : List Fact :=
  when (!canTraverse i.npc i.terrain) (fact "cannot_traverse") ++
  when (obstacleBlocks i.obstacle i.obstacleDistance) (fact "obstacle_blocks") ++
  when (i.stuckCount ≥ 3) (fact "stuck") ++
  when (i.currentTime - i.lastReplanTime ≥ 10) (fact "replan_overdue") ++
  [fact "cost" [toString (cost i)]]

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 'if not can_go': terrain not traversable for this NPC", head := atom "requires_replanning",
    body := [atom "cannot_traverse"] },
  { name := "line 'if blocked': obstacle in the way, avoid", head := atom "avoidance_needed",
    body := [atom "obstacle_blocks"], neg := [atom "cannot_traverse"] },
  { name := "line 'if replan': stuck >= 3", head := atom "requires_replanning",
    body := [atom "stuck"], neg := [atom "cannot_traverse", atom "obstacle_blocks"] },
  { name := "line 'if replan': 10+ time units since last replan", head := atom "requires_replanning",
    body := [atom "replan_overdue"], neg := [atom "cannot_traverse", atom "obstacle_blocks"] },
  { name := "final return: path valid", head := atom "path_valid", body := [],
    neg := [atom "cannot_traverse", atom "obstacle_blocks", atom "stuck", atom "replan_overdue"] },
  { name := "final return: cost = terrain_cost*length // speed", head := atom "estimated_cost" [v "c"],
    body := [atom "cost" [v "c"]],
    neg := [atom "cannot_traverse", atom "obstacle_blocks", atom "stuck", atom "replan_overdue"] }
]

def templates : Templates := [("cannot_traverse", "this NPC type cannot cross this terrain (blocked, or water for civilian/merchant, or difficult for merchant)"),
  ("obstacle_blocks", "the obstacle is within its blocking distance"), ("stuck", "stuck_count is 3 or more"),
  ("replan_overdue", "10 or more time units since the last replan"), ("cost", "the cost would be {0}"),
  ("path_valid", "the path is valid"), ("requires_replanning", "replanning is required"),
  ("avoidance_needed", "avoidance is needed"), ("estimated_cost", "the estimated cost is {0}")]

def model : SpecModel where
  encode := encode
  rules := rules
  templates := templates
  decisions := ["path_valid", "requires_replanning", "avoidance_needed", "estimated_cost"]

structure Out where
  valid : Bool
  replan : Bool
  avoid : Bool
  cost : Int
deriving Repr, DecidableEq

/-- The same function, written directly. -/
def direct (i : Input) : Out :=
  if !canTraverse i.npc i.terrain then ⟨false, true, false, 0⟩
  else if obstacleBlocks i.obstacle i.obstacleDistance then ⟨false, false, true, 0⟩
  else if needsReplan i.stuckCount i.lastReplanTime i.currentTime then ⟨false, true, false, 0⟩
  else ⟨true, false, false, cost i⟩

/-- Q2: a civilian never has a valid path through water, for every input. -/
theorem civilian_water_never_valid (i : Input) (hn : i.npc = .civilian) (ht : i.terrain = .water) :
    (direct i).valid = false := by
  unfold direct canTraverse
  simp [hn, ht]

/-- Q2 (stronger): it always asks for replanning, with cost 0. -/
theorem civilian_water_replans (i : Input) (hn : i.npc = .civilian) (ht : i.terrain = .water) :
    direct i = ⟨false, true, false, 0⟩ := by
  unfold direct canTraverse
  simp [hn, ht]

/-- Q3: for a non-negative path length, whenever the civilian's path is valid, the scout's is
valid on the same terrain/obstacle/timing and costs no more. -/
theorem scout_le_civilian (i : Input) (hl : 0 ≤ i.pathLength)
    (h : (direct { i with npc := .civilian }).valid = true) :
    (direct { i with npc := .scout }).valid = true ∧
    (direct { i with npc := .scout }).cost ≤ (direct { i with npc := .civilian }).cost := by
  have key : ∀ t : Ter, 0 ≤ terrainCost t := by intro t; cases t <;> simp [terrainCost]
  unfold direct at h ⊢
  simp only [canTraverse, needsReplan, obstacleBlocks] at h ⊢
  cases ht : i.terrain <;> cases ho : i.obstacle <;>
    simp_all [cost, npcSpeed, terrainCost] <;>
    (repeat' split) <;> simp_all <;> omega

/-- Q3 fails for a negative path length (the code does not guard it): floor division makes the
scout's cost larger. -/
theorem scout_can_cost_more :
    ∃ i : Input, (direct { i with npc := .civilian }).valid = true ∧
      (direct { i with npc := .scout }).valid = true ∧
      (direct { i with npc := .civilian }).cost < (direct { i with npc := .scout }).cost :=
  ⟨⟨.civilian, .open_, .static, 5, 0, 0, 0, -5⟩, by decide⟩
