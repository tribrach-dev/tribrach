import SpecKit

/-!
# OSPF `determine_neighbor_status` as rules

Python modelled (model.py): dead timer first, then adjacency (Init/TwoWay),
then Full (Full/Loading/Exchange, LSA age < 3600), else nothing.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  state : String
  myPrio : Int
  nbrPrio : Int
  myId : Int
  nbrId : Int
  lastHello : Int
  deadInterval : Int
  lsaAge : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { state := ← getStr j "current_state", myPrio := ← getInt j "my_priority",
         nbrPrio := ← getInt j "neighbor_priority", myId := ← getInt j "my_router_id",
         nbrId := ← getInt j "neighbor_router_id", lastHello := ← getInt j "last_hello_seconds",
         deadInterval := ← getInt j "dead_interval", lsaAge := ← getInt j "lsa_age_seconds" }

def Input.toJson (i : Input) : Json := Json.mkObj
  [("current_state", i.state), ("my_priority", i.myPrio), ("neighbor_priority", i.nbrPrio),
   ("my_router_id", i.myId), ("neighbor_router_id", i.nbrId), ("last_hello_seconds", i.lastHello),
   ("dead_interval", i.deadInterval), ("lsa_age_seconds", i.lsaAge)]

def isAdjState (s : String) : Bool := s == "Init" || s == "TwoWay"
def isFullState (s : String) : Bool := s == "Full" || s == "Loading" || s == "Exchange"
def higherPrio (i : Input) : Bool := i.myPrio > i.nbrPrio || (i.myPrio == i.nbrPrio && i.myId > i.nbrId)

def facts (i : Input) : List Fact :=
  when (i.lastHello ≥ i.deadInterval) (fact "dead") ++
  when (isAdjState i.state) (fact "adjacency_state") ++
  when (isFullState i.state) (fact "full_state") ++
  when (i.lsaAge ≥ 3600) (fact "maxage") ++
  when (higherPrio i) (fact "higher_prio")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 'if is_dead': dead timer expired", head := atom "dead_timer_expired", body := [atom "dead"] },
  { name := "line 'if adjacency_ok': establish adjacency", head := atom "establish_adjacency",
    body := [atom "adjacency_state"], neg := [atom "dead"] },
  { name := "line 'if adjacency_ok': report priority", head := atom "priority_higher",
    body := [atom "adjacency_state", atom "higher_prio"], neg := [atom "dead"] },
  { name := "line 'if lsa_ok': become Full", head := atom "become_full",
    body := [atom "full_state"], neg := [atom "dead", atom "maxage"] },
  { name := "line 'if lsa_ok': report priority", head := atom "priority_higher",
    body := [atom "full_state", atom "higher_prio"], neg := [atom "dead", atom "maxage"] }
]

def templates : Templates := [("dead", "last hello >= dead interval"),
  ("adjacency_state", "state is Init or TwoWay"), ("full_state", "state is Full, Loading or Exchange"),
  ("maxage", "LSA age is 3600 s or more"), ("higher_prio", "local priority/ID beats the neighbor's"),
  ("dead_timer_expired", "the dead timer expired"), ("establish_adjacency", "adjacency establishment proceeds"),
  ("become_full", "neighbor becomes Full"), ("priority_higher", "local router has higher priority")]

def model : SpecModel := { encode := encode, rules := rules, templates := templates, decisions := ["dead_timer_expired", "establish_adjacency", "become_full", "priority_higher"] }

/-- The same function, directly: (establish_adjacency, become_full, priority_higher, dead_timer_expired). -/
def direct (i : Input) : Bool × Bool × Bool × Bool :=
  if i.lastHello ≥ i.deadInterval then (false, false, false, true)
  else if isAdjState i.state then (true, false, higherPrio i, false)
  else if isFullState i.state then
    if i.lsaAge ≥ 3600 then (false, false, false, false)
    else (false, true, higherPrio i, false)
  else (false, false, false, false)

/-- Q2: become_full never comes with a MaxAge LSA, for any state/inputs. -/
theorem full_needs_fresh_lsa (i : Input) (h : (direct i).2.1 = true) : i.lsaAge < 3600 := by
  unfold direct at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · split at h
        · simp at h
        · omega
      · simp at h

/-- Q3: dead_timer_expired holds exactly when last_hello ≥ dead_interval. -/
theorem dead_iff (i : Input) : (direct i).2.2.2 = true ↔ i.lastHello ≥ i.deadInterval := by
  unfold direct
  split
  · simp_all
  · rename_i h
    split
    · simp_all
    · split
      · split <;> simp_all
      · simp_all

theorem dead_at_equal (i : Input) (h : i.lastHello = i.deadInterval) : (direct i).2.2.2 = true :=
  (dead_iff i).2 (by omega)
