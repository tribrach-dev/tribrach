import Tribrach.Relation

/-!
# A restartable backfill under concurrent writes

Version 2 stores each session's length in minutes in a new column, next
to the old column it is computed from (`old`, the length in seconds). New
writers fill both; old rows are filled by a backfill that works through
the table in chunks of ids, while the application keeps writing: it
inserts sessions and extends them (which changes `old`).

The backfill worker, per chunk:

1. `read`: snapshot the chunk's rows (each row's `old` and version);
2. `write`: one UPDATE sets the new column from the snapshot;
3. `advance`: store the progress marker (a separate transaction).

A worker can crash after any step and start again from the marker, so a
chunk can be written twice.

Two designs differ in the UPDATE and in what runs alongside:

* **naive**: the UPDATE writes the snapshot's value whatever happened since,
  and version 1 writers may still be running. An extension between `read`
  and `write` is overwritten with a stale value (`naive_lost_update`), and
  a version 1 writer's rows reach the end of the table with no value
  (`naive_marker_lies`): the marker says done, the table isn't.
* **guarded**: every application write fills both columns (dual writes are
  on before the backfill starts), and the UPDATE only writes a row whose
  version is the snapshot's (`WHERE version = $read`); a row changed since
  was filled by its writer.

Proved for the guarded design, for any per-row transformation `f`:

* `step_preserves`: every step, interleaving and crash keeps the new column
  either empty or exactly `f old`, and filled for every row below the
  marker; so retrying a chunk can't corrupt it;
* `complete_of_marker`: once the marker passes every id, every row holds
  `f old`. The validation condition (`Validated`) is that same statement,
  checked by a query before the column is made required;
* `finish`: progress, if the worker gets to run a chunk's three steps
  without an application write in between often enough (a fairness
  assumption), the marker reaches the end.

Assumptions: ids only grow, so rows inserted after a chunk's scan land
after it; each step is one transaction; rows are never deleted here.
-/

namespace Parking.Backfill

structure Row where
  /-- The old column: the session's length in seconds. -/
  old : Nat
  /-- The new column, empty until written. -/
  new : Option Nat
  /-- Bumped by every application write. -/
  ver : Nat
  deriving DecidableEq, Repr

inductive Stage where
  | idle
  | read
  | written
  deriving DecidableEq, Repr

/-- The two designs. -/
structure Design where
  /-- The backfill's UPDATE checks the row's version. -/
  guarded : Bool
  /-- Every application write fills the new column. -/
  dualWrite : Bool
  deriving DecidableEq, Repr

def naive : Design := ⟨false, false⟩
def guarded : Design := ⟨true, true⟩

structure State where
  rows : Nat → Option Row := fun _ => none
  nextId : Nat := 0
  /-- Every id below it has been backfilled. -/
  marker : Nat := 0
  stage : Stage := .idle
  /-- The chunk being worked: ids from `marker` up to `chunkEnd`. -/
  chunkEnd : Nat := 0
  /-- What `read` saw: each row's old value and version. -/
  snap : Nat → Option (Nat × Nat) := fun _ => none

inductive Op where
  /-- The application inserts a session with this length. -/
  | insert (old : Nat)
  /-- The application extends a session: a new length. -/
  | extend (id old : Nat)
  | read
  | write
  | advance
  | crash
  deriving DecidableEq, Repr

variable (f : Nat → Nat) (d : Design) (chunk : Nat)

/-- What an application write puts in the new column. -/
def appNew (old : Nat) : Option Nat := if d.dualWrite then some (f old) else none

def inChunk (st : State) (id : Nat) : Prop := st.marker ≤ id ∧ id < st.chunkEnd

instance (st : State) (id : Nat) : Decidable (inChunk st id) := by unfold inChunk; infer_instance

/-- The backfill's UPDATE for one row. -/
def writeRow (st : State) (id : Nat) : Option Row :=
  match st.rows id, st.snap id with
  | some r, some (o, v) => if d.guarded && r.ver != v then some r else some { r with new := some (f o) }
  | r, _ => r

def step : Op → State → Option State
  | .insert o, st => some { st with
      rows := fun x => if x = st.nextId then some ⟨o, appNew f d o, 0⟩ else st.rows x
      nextId := st.nextId + 1 }
  | .extend id o, st => (st.rows id).map fun r => { st with
      rows := fun x => if x = id then some { r with old := o, new := if d.dualWrite then some (f o) else r.new, ver := r.ver + 1 } else st.rows x }
  | .read, st => if st.stage = .idle then
      let e := min (st.marker + chunk) st.nextId
      some { st with
        stage := .read
        chunkEnd := e
        snap := fun x => if st.marker ≤ x ∧ x < e then (st.rows x).map (fun r => (r.old, r.ver)) else none }
    else none
  | .write, st => if st.stage = .read then
      some { st with
        rows := fun x => if inChunk st x then writeRow f d st x else st.rows x
        stage := .written }
    else none
  | .advance, st => if st.stage = .written then
      some { st with marker := st.chunkEnd, stage := .idle, snap := fun _ => none }
    else none
  | .crash, st => some { st with stage := .idle, snap := fun _ => none }

def run (ops : List Op) : State := ops.foldl (fun st op => (step f d chunk op st).getD st) {}

/-! ## The naive design's counterexamples -/

/-- A chunk is read, the application extends a session, then the chunk is
written: the session's new column holds the old length. -/
def lostUpdate : List Op := [.insert 3600, .read, .extend 0 7200, .write, .advance]

theorem naive_lost_update :
    (run (· / 60) naive 10 lostUpdate).rows 0 = some ⟨7200, some 60, 1⟩ := by decide +kernel

/-- A version 1 writer inserts a session after the chunk is done: the
marker has passed every id it saw, and the table still has a row with no
value, so the marker alone can't say the backfill is complete. -/
theorem naive_marker_lies :
    let st := run (· / 60) naive 1 (lostUpdate ++ [.insert 1800])
    st.marker = 1 ∧ st.nextId = 2 ∧ (st.rows 1).map (·.new) = some none := by decide +kernel

/-! ## The guarded design -/

structure Inv (st : State) : Prop where
  /-- The new column is empty or exactly `f old`. -/
  consistent : ∀ id r, st.rows id = some r → r.new = none ∨ r.new = some (f r.old)
  /-- Rows below the marker are filled. -/
  below : ∀ id r, st.rows id = some r → id < st.marker → r.new ≠ none
  ids : ∀ id, st.rows id ≠ none → id < st.nextId
  bounds : st.marker ≤ st.chunkEnd ∧ st.chunkEnd ≤ st.nextId
  /-- The snapshot holds only the chunk, and only while a chunk is worked. -/
  snapIn : ∀ id, st.snap id ≠ none → inChunk st id ∧ st.stage ≠ .idle
  /-- Versions only grow. -/
  snapVer : ∀ id o v r, st.snap id = some (o, v) → st.rows id = some r → v ≤ r.ver
  /-- A row whose version is the snapshot's still has the snapshot's old value. -/
  snapOld : st.stage = .read → ∀ id o v r, st.snap id = some (o, v) → st.rows id = some r → r.ver = v → r.old = o
  /-- A row changed since the snapshot was filled by its writer. -/
  snapChanged : st.stage = .read → ∀ id o v r, st.snap id = some (o, v) → st.rows id = some r → r.ver ≠ v → r.new ≠ none
  /-- Every row in the chunk was seen by the snapshot. -/
  snapCovers : st.stage = .read → ∀ id, inChunk st id → st.rows id ≠ none → st.snap id ≠ none
  /-- After the write, the chunk is filled. -/
  writtenFilled : st.stage = .written → ∀ id r, inChunk st id → st.rows id = some r → r.new ≠ none

theorem inv_empty : Inv f {} := by
  constructor <;> intros <;> simp_all

theorem writeRow_cases (st : State) (x : Nat) (r : Row) (h : writeRow f guarded st x = some r) :
    ∃ r0, st.rows x = some r0 ∧
      ((st.snap x = none ∧ r = r0) ∨
       (∃ o v, st.snap x = some (o, v) ∧ r0.ver ≠ v ∧ r = r0) ∨
       (∃ o v, st.snap x = some (o, v) ∧ r0.ver = v ∧ r = { r0 with new := some (f o) })) := by
  unfold writeRow at h
  cases hr : st.rows x with
  | none => simp [hr] at h
  | some r0 =>
    cases hs : st.snap x with
    | none => simp [hr, hs] at h; exact ⟨r0, rfl, Or.inl ⟨rfl, h.symm⟩⟩
    | some p =>
      obtain ⟨o, v⟩ := p
      simp only [hr, hs] at h
      by_cases hv : r0.ver = v
      · have : (guarded.guarded && r0.ver != v) = false := by simp [hv]
        rw [this] at h; simp only [Bool.false_eq_true, ite_false] at h
        have h' := Option.some.inj h; subst h'
        exact ⟨r0, rfl, Or.inr (Or.inr ⟨o, v, rfl, hv, rfl⟩)⟩
      · have : (guarded.guarded && r0.ver != v) = true := by simp [guarded, hv]
        rw [this] at h; simp only [ite_true] at h
        have h' := Option.some.inj h; subst h'
        exact ⟨r0, rfl, Or.inr (Or.inl ⟨o, v, rfl, hv, rfl⟩)⟩

/-- **Every step keeps the invariant**, whatever the interleaving of
application writes, backfill steps, crashes and retried chunks. -/
theorem step_preserves (op : Op) (st st' : State) (h : Inv f st) (hs : step f guarded chunk op st = some st') :
    Inv f st' := by
  have hb := h.bounds
  cases op with
  | insert o =>
    simp only [step] at hs
    cases hs
    have hrow : st.rows st.nextId = none := by
      cases hr : st.rows st.nextId with
      | none => rfl
      | some r => exact absurd (h.ids _ (by simp [hr])) (Nat.lt_irrefl _)
    have hsnap : st.snap st.nextId = none := by
      cases hsn : st.snap st.nextId with
      | none => rfl
      | some p => have := (h.snapIn st.nextId (by simp [hsn])).1; unfold inChunk at this; omega
    constructor
    · intro id r hr; simp only at hr; split at hr
      · cases hr; simp [appNew, guarded]
      · exact h.consistent id r hr
    · intro id r hr hlt; simp only at hr hlt; split at hr
      · omega
      · exact h.below id r hr hlt
    · intro id hn; simp only at hn ⊢; split at hn
      · omega
      · have := h.ids id hn; omega
    · simp only; omega
    · intro id hn; exact h.snapIn id hn
    · intro id o' v r hsn hr; simp only at hr; split at hr
      · subst id; simp [hsnap] at hsn
      · exact h.snapVer id o' v r hsn hr
    · intro hst id o' v r hsn hr hv; simp only at hr; split at hr
      · subst id; simp [hsnap] at hsn
      · exact h.snapOld hst id o' v r hsn hr hv
    · intro hst id o' v r hsn hr hv; simp only at hr; split at hr
      · subst id; simp [hsnap] at hsn
      · exact h.snapChanged hst id o' v r hsn hr hv
    · intro hst id hin hn; simp only at hn; split at hn
      · subst id; unfold inChunk at hin; simp only at hin; omega
      · exact h.snapCovers hst id hin hn
    · intro hst id r hin hr; simp only at hr; split at hr
      · subst id; unfold inChunk at hin; simp only at hin; omega
      · exact h.writtenFilled hst id r hin hr
  | extend id o =>
    simp only [step] at hs
    cases hr0 : st.rows id with
    | none => simp [hr0] at hs
    | some r0 =>
      simp only [hr0, Option.map_some] at hs
      cases hs
      have hid := h.ids id (by simp [hr0])
      constructor
      · intro x r hr; simp only at hr; split at hr
        · cases hr; simp [guarded]
        · exact h.consistent x r hr
      · intro x r hr hlt; simp only at hr; split at hr
        · cases hr; simp [guarded]
        · exact h.below x r hr hlt
      · intro x hn; simp only at hn; split at hn
        · subst x; exact hid
        · exact h.ids x hn
      · exact hb
      · intro x hn; exact h.snapIn x hn
      · intro x o' v r hsn hr; simp only at hr; split at hr
        · subst x; cases hr; have := h.snapVer id o' v r0 hsn hr0; simp only; omega
        · exact h.snapVer x o' v r hsn hr
      · intro hst x o' v r hsn hr hv; simp only at hr; split at hr
        · subst x; cases hr; have := h.snapVer id o' v r0 hsn hr0; simp only at hv; omega
        · exact h.snapOld hst x o' v r hsn hr hv
      · intro hst x o' v r hsn hr hv; simp only at hr; split at hr
        · cases hr; simp [guarded]
        · exact h.snapChanged hst x o' v r hsn hr hv
      · intro hst x hin hn; simp only at hn; split at hn
        · subst x; exact h.snapCovers hst id hin (by simp [hr0])
        · exact h.snapCovers hst x hin hn
      · intro hst x r hin hr; simp only at hr; split at hr
        · cases hr; simp [guarded]
        · exact h.writtenFilled hst x r hin hr
  | read =>
    simp only [step] at hs
    split at hs
    · rename_i hidle
      cases hs
      constructor
      · exact h.consistent
      · exact h.below
      · exact h.ids
      · simp only; omega
      · intro x hn; simp only at hn ⊢
        split at hn
        · rename_i hx; exact ⟨by unfold inChunk; simp only; omega, by simp⟩
        · simp at hn
      · intro x o' v r hsn hr; simp only at hsn; split at hsn
        · rw [hr] at hsn; simp at hsn; omega
        · simp at hsn
      · intro _ x o' v r hsn hr _; simp only at hsn; split at hsn
        · rw [hr] at hsn; simp at hsn; exact hsn.1
        · simp at hsn
      · intro _ x o' v r hsn hr hv; simp only at hsn; split at hsn
        · rw [hr] at hsn; simp at hsn; exact absurd hsn.2 hv
        · simp at hsn
      · intro _ x hin hn; simp only at hn ⊢; unfold inChunk at hin; simp only at hin
        split
        · cases hr : st.rows x with
          | none => exact absurd hr hn
          | some r => simp
        · omega
      · intro hst; simp at hst
    · cases hs
  | write =>
    simp only [step] at hs
    split at hs
    · rename_i hread
      cases hs
      constructor
      · intro x r hr; simp only at hr; split at hr
        · obtain ⟨r0, hr0, hc⟩ := writeRow_cases f st x r hr
          rcases hc with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨o, v, hsn, hv, rfl⟩
          · exact h.consistent x _ hr0
          · exact h.consistent x _ hr0
          · right; simp [h.snapOld hread x o v _ hsn hr0 hv]
        · exact h.consistent x r hr
      · intro x r hr hlt; simp only at hr hlt; split at hr
        · rename_i hin; unfold inChunk at hin; omega
        · exact h.below x r hr hlt
      · intro x hn; simp only at hn; split at hn
        · cases hw : writeRow f guarded st x with
          | none => exact absurd hw hn
          | some r =>
            obtain ⟨r0, hr0, _⟩ := writeRow_cases f st x r hw
            exact h.ids x (by simp [hr0])
        · exact h.ids x hn
      · exact hb
      · intro x hn; exact ⟨(h.snapIn x hn).1, by simp⟩
      · intro x o' v r hsn hr; simp only at hr; split at hr
        · obtain ⟨r0, hr0, hc⟩ := writeRow_cases f st x r hr
          have := h.snapVer x o' v r0 hsn hr0
          rcases hc with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simpa using this
        · exact h.snapVer x o' v r hsn hr
      · intro hst; simp at hst
      · intro hst; simp at hst
      · intro hst; simp at hst
      · intro _ x r hin hr
        have hin' : inChunk st x := hin
        simp only at hr; split at hr
        · obtain ⟨r0, hr0, hc⟩ := writeRow_cases f st x r hr
          rcases hc with ⟨hsn, rfl⟩ | ⟨o, v, hsn, hv, rfl⟩ | ⟨_, _, _, _, rfl⟩
          · exact absurd hsn (h.snapCovers hread x hin' (by simp [hr0]))
          · exact h.snapChanged hread x o v _ hsn hr0 hv
          · simp
        · contradiction
    · cases hs
  | advance =>
    simp only [step] at hs
    split at hs
    · rename_i hw
      cases hs
      constructor
      · exact h.consistent
      · intro x r hr hlt; simp only at hlt
        by_cases hx : x < st.marker
        · exact h.below x r hr hx
        · exact h.writtenFilled hw x r ⟨by omega, hlt⟩ hr
      · exact h.ids
      · simp only; omega
      · intro x hn; simp at hn
      · intro x o v r hsn; simp at hsn
      · intro hst; simp at hst
      · intro hst; simp at hst
      · intro hst; simp at hst
      · intro hst; simp at hst
    · cases hs
  | crash =>
    simp only [step] at hs
    cases hs
    constructor
    · exact h.consistent
    · exact h.below
    · exact h.ids
    · exact hb
    · intro x hn; simp at hn
    · intro x o v r hsn; simp at hsn
    · intro hst; simp at hst
    · intro hst; simp at hst
    · intro hst; simp at hst
    · intro hst; simp at hst

/-- The validation condition: every row's new column is `f old`. A query
checks it (`count(*) WHERE new IS DISTINCT FROM f(old)` is 0) before the
column is made required. -/
def Validated (st : State) : Prop := ∀ id r, st.rows id = some r → r.new = some (f r.old)

/-- **The marker can't claim completion falsely**: once it passes every
id, the table is validated. -/
theorem complete_of_marker (st : State) (h : Inv f st) (hm : st.nextId ≤ st.marker) : Validated f st := by
  intro id r hr
  have hlt := h.ids id (by simp [hr])
  have hn := h.below id r hr (by omega)
  rcases h.consistent id r hr with h0 | h0
  · exact absurd h0 hn
  · exact h0

/-! ## Progress -/

/-- One chunk, start to end, with no application write in between. -/
def round (st : State) : State :=
  (((step f guarded chunk .read st).bind (step f guarded chunk .write)).bind (step f guarded chunk .advance)).getD st

theorem round_spec (st : State) (h : Inv f st) (hidle : st.stage = .idle) :
    Inv f (round f chunk st) ∧ (round f chunk st).stage = .idle ∧ (round f chunk st).nextId = st.nextId ∧
      (round f chunk st).marker = min (st.marker + chunk) st.nextId := by
  let s1 : State := { st with
    stage := .read
    chunkEnd := min (st.marker + chunk) st.nextId
    snap := fun x => if st.marker ≤ x ∧ x < min (st.marker + chunk) st.nextId then (st.rows x).map (fun r => (r.old, r.ver)) else none }
  have h1 : step f guarded chunk .read st = some s1 := by simp [step, hidle, s1]
  let s2 : State := { s1 with rows := fun x => if inChunk s1 x then writeRow f guarded s1 x else s1.rows x, stage := .written }
  have h2 : step f guarded chunk .write s1 = some s2 := by simp [step, s1, s2]
  let s3 : State := { s2 with marker := s2.chunkEnd, stage := .idle, snap := fun _ => none }
  have h3 : step f guarded chunk .advance s2 = some s3 := by simp [step, s2, s3]
  have hr : round f chunk st = s3 := by simp [round, h1, h2, h3]
  have i1 := step_preserves f chunk _ _ _ h h1
  have i2 := step_preserves f chunk _ _ _ i1 h2
  have i3 := step_preserves f chunk _ _ _ i2 h3
  rw [hr]
  exact ⟨i3, rfl, rfl, rfl⟩

def rounds : Nat → State → State
  | 0, st => st
  | n + 1, st => rounds n (round f chunk st)

/-- **Progress**: with chunks of at least one row, and the worker getting
to run whole chunks (a fairness assumption: here, no application write
lands inside one), the marker passes every id within as many chunks as
there are rows left, and the table is validated. -/
theorem finish (n : Nat) (st : State) (h : Inv f st) (hidle : st.stage = .idle) (hc : 1 ≤ chunk)
    (hn : st.nextId - st.marker ≤ n) : Validated f (rounds f chunk n st) := by
  induction n generalizing st with
  | zero => exact complete_of_marker f st h (by omega)
  | succ n ih =>
    have ⟨hi, hs, hnext, hm⟩ := round_spec f chunk st h hidle
    exact ih _ hi hs (by rw [hnext, hm]; omega)

/-- The guarded design as a relational model: any trace keeps the
invariant (`Tribrach.trace_preserves`). -/
def model : Tribrach.RelModel where
  State := State
  Inv := Inv f
  Op := Op
  Err := Empty
  allowed op st out := match step f guarded chunk op st with
    | some st' => out = .done st'
    | none => out = .refused

theorem model_preserves : (model f chunk).Preserves := by
  intro op st out hinv hallowed
  simp only [model] at hallowed
  split at hallowed
  · rename_i st' hs; subst hallowed; exact step_preserves f chunk op st st' hinv hs
  · subst hallowed; exact hinv

/-- On the naive design's schedules, the guarded design ends right. -/
theorem guarded_no_lost_update :
    (run (· / 60) guarded 10 lostUpdate).rows 0 = some ⟨7200, some 120, 1⟩ := by decide +kernel

/-! ## Bounded search over interleavings

Before the proof, a search: every sequence of up to `depth` ops from a
small alphabet, for each combination of the two coordination rules. A
violation is a row whose new column is neither empty nor `f old`, or a
marker past every id while some row isn't filled. -/

def alphabet : List Op := [.insert 3600, .insert 1800, .extend 0 7200, .read, .write, .advance, .crash]

def violation (st : State) : Bool :=
  let ok (r : Row) := r.new == some (r.old / 60)
  let rows := (List.range st.nextId).filterMap st.rows
  rows.any (fun r => r.new != none && !ok r) ||
    (st.stage == .idle && st.nextId ≤ st.marker && rows.any (fun r => !ok r))

/-- The first violating sequence of exactly `k` ops, and how many
sequences were run. -/
partial def searchAt (d : Design) (k : Nat) : Option (List Op) × Nat :=
  let rec go (st : State) (k : Nat) (acc : List Op) : Option (List Op) × Nat :=
    if violation st then (some acc.reverse, 1)
    else if k = 0 then (none, 1)
    else alphabet.foldl (fun (found, n) op =>
      match found with
      | some _ => (found, n)
      | none =>
        match step (· / 60) d 1 op st with
        | none => (none, n)
        | some st' => let (r, m) := go st' (k - 1) (op :: acc); (r, n + m)) (none, 0)
  go {} k []

/-- Iterative deepening: the shortest violating sequence within `depth`
ops, if any, and the sequences run. -/
def search (d : Design) (depth : Nat) : Option (List Op) × Nat :=
  (List.range (depth + 1)).foldl (fun (found, n) k =>
    match found with
    | some _ => (found, n)
    | none => let (r, m) := searchAt d k; (r, n + m)) (none, 0)

def Op.render : Op → String
  | .insert o => s!"insert({o})" | .extend i o => s!"extend({i}, {o})" | .read => "read"
  | .write => "write" | .advance => "advance" | .crash => "crash"

end Parking.Backfill
