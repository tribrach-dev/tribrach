import ParkingStore.Tables

/-!
# Version 2: EV charging, by expand and contract

Version 2 asks each session whether the car will charge, and queues the
ones that will for a charger. The store gets there in two migrations, with
old and new writers running side by side in between:

1. **expand**: `sessions` gains a nullable `ev_charging` column and a
   `charge_queue` table appears (one row per queued session, deleted with
   it). Version 1 writers keep working; their sessions have no answer.
2. **contract**: `ev_charging` becomes required. Only safe once every
   version 1 writer is gone and every old row has an answer.

Rolling back from expand to version 1 drops the column and the queue.

The model side: `State2` is version 2's state, `expand` is the migration
and `shrink` the rollback. `expand_inv` and `shrink_inv` say both keep the
version 1 invariants; `expand_shrink_iff` says exactly what a rollback
loses. The store side (what a real database does with old and new writers
in each phase) is in `ParkingStore.MigrationExport`.
-/

namespace Parking.Store

open Lean Tribrach Schema Table

/-! ## The model -/

structure EvSession where
  base : Session
  /-- Will the car charge? `none` when a version 1 writer stored it. -/
  ev : Option Bool
  deriving DecidableEq, Repr

structure State2 where
  sessions : List EvSession := []
  auths : List Auth := []
  /-- Ids of the sessions queued for a charger. -/
  queue : List String := []
  deriving DecidableEq, Repr

/-- The migration: every session so far has no answer, and nothing is queued. -/
def expand (st : State) : State2 := { sessions := st.sessions.map (⟨·, none⟩), auths := st.auths }

/-- The rollback: drop the answers and the queue. -/
def shrink (st : State2) : State := { sessions := st.sessions.map (·.base), auths := st.auths }

structure Inv2 (st : State2) : Prop where
  base : Inv (shrink st)
  /-- Only a session that will charge is queued. -/
  queued : ∀ q ∈ st.queue, ∃ s ∈ st.sessions, s.base.id = q ∧ s.ev = some true

theorem shrink_expand (st : State) : shrink (expand st) = st := by
  cases st; simp [shrink, expand, Function.comp_def]

/-- **The migration keeps every version 1 invariant** and queues nothing. -/
theorem expand_inv {st : State} (h : Inv st) : Inv2 (expand st) :=
  ⟨by rw [shrink_expand]; exact h, by simp [expand]⟩

/-- **A rollback keeps every version 1 invariant.** -/
theorem shrink_inv {st : State2} (h : Inv2 st) : Inv (shrink st) := h.base

/-- **What a rollback loses**: migrating again gives back the same state
exactly when nothing was queued and no session had an answer. Any answer a
version 2 writer stored is gone after a rollback. -/
theorem expand_shrink_iff (st : State2) :
    expand (shrink st) = st ↔ st.queue = [] ∧ ∀ s ∈ st.sessions, s.ev = none := by
  cases st with
  | mk ss as q =>
    simp only [expand, shrink, List.map_map, State2.mk.injEq, true_and]
    constructor
    · rintro ⟨hs, rfl⟩
      refine ⟨rfl, fun s hm => ?_⟩
      have : (⟨s.base, none⟩ : EvSession) ∈ ss := by
        rw [← hs]; exact List.mem_map.mpr ⟨s, hm, rfl⟩
      have key : ∀ (l : List EvSession), l.map (fun x => (⟨x.base, none⟩ : EvSession)) = l →
          ∀ y ∈ l, y.ev = none := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          intro h y hy
          simp only [List.map_cons, List.cons.injEq] at h
          rcases List.mem_cons.mp hy with rfl | hy
          · rw [← h.1]
          · exact ih h.2 y hy
      exact key ss hs s hm
    · rintro ⟨rfl, hn⟩
      refine ⟨?_, rfl⟩
      conv => rhs; rw [← List.map_id ss]
      apply List.map_congr_left
      intro s hm
      cases s with
      | mk b e =>
        have he : e = none := hn _ hm
        simp [he]

/-! ## The tables in each phase -/

def addField (t : Ty) (f : String × Ty × Bool) : Ty :=
  match t with
  | .obj fs => .obj (fs ++ [f])
  | t => t

/-- What a strict reader of the expanded table expects. -/
def sessionTyExpand : Ty := addField sessionTy (opt "ev_charging" .bool)
def sessionTyContract : Ty := addField sessionTy (req "ev_charging" .bool)

def queueTy : Ty := .obj [
  req "session" (.str (some 1) (some 40) (some .slug)),
  req "queued_at" (.str (pat := some .instant))]

def phaseTables (sessions : Ty) : Except String (List Table) := do
  return [
    ← Table.ofTy "authorizations" authTy ["id"],
    ← Table.ofTy "sessions" sessions ["id"] (unique := [["auth"]])
      (foreignKeys := [{ cols := ["auth"], table := "authorizations", refCols := ["id"], onDelete := .restrict }]),
    ← Table.ofTy "charge_queue" queueTy ["session"]
      (foreignKeys := [{ cols := ["session"], table := "sessions", refCols := ["id"], onDelete := .cascade }])]

def buildVersions : Except String (List (String × List Table)) := do
  return [("expand", ← phaseTables sessionTyExpand), ("contract", ← phaseTables sessionTyContract),
    ("v1", tables)]

def versions : List (String × List Table) := match buildVersions with
  | .ok vs => vs
  | .error _ => []

def tablesOf (v : String) : List Table := ((versions.find? (·.1 == v)).map (·.2)).getD tables

/-! ## Writers -/

/-- A version 1 writer: the session's row, as before. -/
def writeV1 (a : Auth) (s : Session) : List Step :=
  [.insert "authorizations" a.row, .insert "sessions" s.row]

/-- A version 2 writer: the answer too, and a queue row when the car will charge. -/
def writeV2 (a : Auth) (s : Session) (ev : Bool) (at_ : Int) : List Step :=
  [.insert "authorizations" a.row, .insert "sessions" (s.row ++ [("ev_charging", .bool ev)])] ++
  (if ev then [.insert "charge_queue" [("session", .text s.id), ("queued_at", .int at_)]] else [])

end Parking.Store
