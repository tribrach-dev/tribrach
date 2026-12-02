import Tribrach.Relation

/-!
# Crashes between paying and storing, and recovery

`persist` (in `ParkingStore.Model`) asks payments for an authorization and
stores the session in one step. A real service does those in separate
steps, against two systems: payments is outside the database, so no
PostgreSQL transaction covers both. A worker can crash between any two
steps, and a client that never got its answer retries. This file models
the steps of one request and the crashes between them, for two designs.

**Naive** (`Naive`): each attempt asks payments for a new authorization,
then stores a session, then answers. A crash after storing loses the
answer; the client's retry is a new attempt, so it pays and stores again
(`naive_retry_charges_twice`). A crash after paying leaves an
authorization nothing records (`naive_orphan_invisible`).

**Keyed** (`Keyed`): the client sends an idempotency key with the request.

1. `start`: the service writes a request record (pending) before anything
   else. A request already done is answered from the store.
2. `authorize`: payments is asked with the request's key, and gives the
   same authorization for the same key.
3. `commit`: one database transaction stores the session (one per request
   key: a unique key) and marks the request done.
4. `respond`: the client gets its answer.

`crash` can happen at every boundary; a `reconcile` worker settles any
request not done: it asks payments for the key's authorization and stores
the session, or marks the request failed when there is none.

Proved for the keyed design (`Keyed.step_preserves`, any trace by
`Tribrach.trace_preserves`):

* a stored session's authorization is the one payments gave for its
  request (so reconciliation never stores an unauthorized session);
* no authorization backs two requests' sessions;
* a client that got a success has a stored session;
* every authorization is visible: its request has a record, and a record
  not done is what reconciliation works through.

Progress, under stated assumptions (`Keyed.drain`): once no attempt is
running, reconciling each request with a record leaves no request pending
and every authorization with a stored session.

Assumptions, not guarantees: payments is simulated deterministically and
answers the same key with the same authorization (`Keyed.pay`); the store
keeps one session per request key (the unique key the PostgreSQL replay
tests); reconciliation runs. Durability of a commit is the store's.
-/

namespace Parking.Recovery

/-- Where an attempt is. -/
inductive Stage where
  | started
  | authorized (auth : Nat)
  | committed
  deriving DecidableEq, Repr

/-- What a request record says. -/
inductive Status where
  | pending
  | done
  | failed
  deriving DecidableEq, Repr

/-- One step of the workflow, or a crash. `start k` is a client sending
request `k` (or retrying it); attempts are numbered as they start. -/
inductive Op where
  | start (key : Nat)
  | authorize (attempt : Nat)
  | decline (attempt : Nat)
  | commit (attempt : Nat)
  | respond (attempt : Nat)
  | crash (attempt : Nat)
  | reconcile (key : Nat)
  deriving DecidableEq, Repr

/-! ## Naive -/

namespace Naive

structure State where
  /-- Authorizations payments gave, by id. -/
  auths : List Nat := []
  /-- Stored sessions: (request key, authorization). -/
  sessions : List (Nat × Nat) := []
  /-- Requests whose client got a success. -/
  responded : List Nat := []
  /-- Live attempts: (attempt, request key, stage). -/
  attempts : List (Nat × Nat × Stage) := []
  nextAttempt : Nat := 0
  deriving Repr

def stageOf (st : State) (a : Nat) : Option (Nat × Stage) :=
  (st.attempts.find? (·.1 == a)).map (·.2)

def set (st : State) (a k : Nat) (s : Stage) : State :=
  { st with attempts := st.attempts.map fun p => if p.1 == a then (a, k, s) else p }

def drop (st : State) (a : Nat) : State := { st with attempts := st.attempts.filter (·.1 != a) }

def step : Op → State → Option State
  | .start k, st => some
      { st with
        attempts := st.attempts ++ [(st.nextAttempt, k, .started)]
        nextAttempt := st.nextAttempt + 1 }
  | .authorize a, st => match stageOf st a with
    | some (k, .started) =>
      let i := st.auths.length
      some (set { st with auths := st.auths ++ [i] } a k (.authorized i))
    | _ => none
  | .decline a, st => match stageOf st a with
    | some (_, .started) => some (drop st a)
    | _ => none
  | .commit a, st => match stageOf st a with
    | some (k, .authorized i) => some (set { st with sessions := st.sessions ++ [(k, i)] } a k .committed)
    | _ => none
  | .respond a, st => match stageOf st a with
    | some (k, .committed) => some (drop { st with responded := st.responded ++ [k] } a)
    | _ => none
  | .crash a, st => (stageOf st a).map fun _ => drop st a
  | .reconcile _, _ => none

/-- Run ops in order, skipping any that aren't enabled. -/
def run (ops : List Op) : State := ops.foldl (fun st op => (step op st).getD st) {}

end Naive

/-! ## Keyed -/

namespace Keyed

structure State where
  /-- Payments' authorization for each idempotency key. -/
  auth : Nat → Option Nat := fun _ => none
  nextAuth : Nat := 0
  /-- The stored session's authorization, per request key. -/
  session : Nat → Option Nat := fun _ => none
  /-- The request record, per request key. -/
  record : Nat → Option Status := fun _ => none
  /-- Whether the client got a success, per request key. -/
  responded : Nat → Bool := fun _ => false
  /-- Live attempts: request key and stage, per attempt. -/
  attempts : Nat → Option (Nat × Stage) := fun _ => none
  nextAttempt : Nat := 0

def upd {β : Type} (f : Nat → β) (k : Nat) (v : β) : Nat → β := fun x => if x = k then v else f x

@[simp] theorem upd_same {β : Type} (f : Nat → β) (k : Nat) (v : β) : upd f k v k = v := by simp [upd]
theorem upd_apply {β : Type} (f : Nat → β) (k x : Nat) (v : β) : upd f k v x = if x = k then v else f x := rfl

/-- Payments, simulated: the same key gets the same authorization, a new
key a fresh one. An assumption about the real service. -/
def pay (st : State) (k : Nat) : Nat × State :=
  match st.auth k with
  | some i => (i, st)
  | none => (st.nextAuth, { st with auth := upd st.auth k (some st.nextAuth), nextAuth := st.nextAuth + 1 })

def step : Op → State → Option State
  | .start k, st => match st.record k with
    | some .done => some { st with responded := upd st.responded k true }
    | _ => some
      { st with
        record := upd st.record k (some .pending)
        attempts := upd st.attempts st.nextAttempt (some (k, .started))
        nextAttempt := st.nextAttempt + 1 }
  | .authorize a, st => match st.attempts a with
    | some (k, .started) =>
      let p := pay st k
      some { p.2 with attempts := upd p.2.attempts a (some (k, .authorized p.1)) }
    | _ => none
  | .decline a, st => match st.attempts a with
    | some (_, .started) => some { st with attempts := upd st.attempts a none }
    | _ => none
  | .commit a, st => match st.attempts a with
    | some (k, .authorized i) => some
      { st with
        session := upd st.session k (some ((st.session k).getD i))
        record := upd st.record k (some .done)
        attempts := upd st.attempts a (some (k, .committed)) }
    | _ => none
  | .respond a, st => match st.attempts a with
    | some (k, .committed) => some
      { st with
        responded := upd st.responded k true
        attempts := upd st.attempts a none }
    | _ => none
  | .crash a, st => (st.attempts a).map fun _ => { st with attempts := upd st.attempts a none }
  | .reconcile k, st => match st.record k, st.auth k with
    | none, _ | some .done, _ => none
    | some _, some i => some
      { st with
        session := upd st.session k (some ((st.session k).getD i))
        record := upd st.record k (some .done) }
    | some _, none => some { st with record := upd st.record k (some .failed) }

def run (ops : List Op) : State := ops.foldl (fun st op => (step op st).getD st) {}

/-- What holds in every state the keyed design reaches. -/
structure Inv (st : State) : Prop where
  paid : ∀ k i, st.session k = some i → st.auth k = some i
  responded : ∀ k, st.responded k = true → st.session k ≠ none
  visible : ∀ k, st.auth k ≠ none → st.record k ≠ none
  done : ∀ k, st.record k = some .done → st.session k ≠ none
  attemptAuth : ∀ a k i, st.attempts a = some (k, .authorized i) → st.auth k = some i
  attemptCommitted : ∀ a k, st.attempts a = some (k, .committed) → st.session k ≠ none
  attemptRecord : ∀ a k s, st.attempts a = some (k, s) → st.record k ≠ none
  fresh : ∀ k i, st.auth k = some i → i < st.nextAuth
  inj : ∀ k₁ k₂ i, st.auth k₁ = some i → st.auth k₂ = some i → k₁ = k₂

theorem inv_empty : Inv {} := by
  constructor <;> intros <;> simp_all

/-- No authorization backs two requests' sessions. -/
theorem one_auth_each {st : State} (h : Inv st) {k₁ k₂ i} (h₁ : st.session k₁ = some i)
    (h₂ : st.session k₂ = some i) : k₁ = k₂ :=
  h.inj k₁ k₂ i (h.paid _ _ h₁) (h.paid _ _ h₂)

/-- A request with an authorization and no session has a record that
isn't done: reconciliation can find it. -/
theorem orphan_visible {st : State} (h : Inv st) {k} (ha : st.auth k ≠ none) (hs : st.session k = none) :
    ∃ s, st.record k = some s ∧ s ≠ .done := by
  cases hr : st.record k with
  | none => exact absurd hr (h.visible k ha)
  | some s =>
    refine ⟨s, rfl, ?_⟩
    rintro rfl
    exact h.done k hr hs

/-- **Every step keeps the invariant**, crashes and reconciliation
included. -/
theorem step_preserves (op : Op) (st st' : State) (h : Inv st) (hs : step op st = some st') : Inv st' := by
  cases op with
  | start k =>
    simp only [step] at hs
    split at hs <;> (cases hs)
    · constructor <;> simp only [upd_apply]
      · exact h.paid
      · intro x hx; split at hx
        · subst x; rename_i hr; exact h.done _ hr
        · exact h.responded x hx
      all_goals first
        | exact h.visible | exact h.done | exact h.attemptAuth | exact h.attemptCommitted
        | exact h.attemptRecord | exact h.fresh | exact h.inj
    · constructor <;> simp only [upd_apply]
      · exact h.paid
      · exact h.responded
      · intro x hx; split <;> simp_all [h.visible x hx]
      · intro x hx; split at hx
        · cases hx
        · exact h.done x hx
      · intro a x i hx; split at hx
        · cases hx
        · exact h.attemptAuth a x i hx
      · intro a x hx; split at hx
        · cases hx
        · exact h.attemptCommitted a x hx
      · intro a x s hx; split at hx
        · cases hx; simp
        · split
          · simp
          · exact h.attemptRecord a x s hx
      · exact h.fresh
      · exact h.inj
  | authorize a =>
    simp only [step] at hs
    split at hs
    · rename_i k ha
      simp only [pay] at hs
      split at hs
      · rename_i i hi
        cases hs
        constructor <;> simp only [upd_apply]
        · exact h.paid
        · exact h.responded
        · exact h.visible
        · exact h.done
        · intro b x j hx; split at hx
          · cases hx; exact hi
          · exact h.attemptAuth b x j hx
        · intro b x hx; split at hx
          · cases hx
          · exact h.attemptCommitted b x hx
        · intro b x s hx; split at hx
          · cases hx; exact h.attemptRecord a _ _ ha
          · exact h.attemptRecord b x s hx
        · exact h.fresh
        · exact h.inj
      · rename_i hi
        cases hs
        constructor <;> simp only [upd_apply]
        · intro x j hx; split
          · subst x; exact absurd (h.paid _ _ hx) (by simp [hi])
          · exact h.paid x j hx
        · exact h.responded
        · intro x hx; split at hx
          · subst x; exact h.attemptRecord a _ _ ha
          · exact h.visible x hx
        · exact h.done
        · intro b x j hx; split at hx
          · cases hx; simp
          · split
            · subst x; exact absurd (h.attemptAuth b _ j hx) (by simp [hi])
            · exact h.attemptAuth b x j hx
        · intro b x hx; split at hx
          · cases hx
          · exact h.attemptCommitted b x hx
        · intro b x s hx; split at hx
          · cases hx; exact h.attemptRecord a _ _ ha
          · exact h.attemptRecord b x s hx
        · intro x j hx; split at hx
          · cases hx; omega
          · have := h.fresh x j hx; omega
        · intro x y j hx hy
          split at hx <;> split at hy
          · subst_vars; rfl
          · cases hx; have := h.fresh y _ hy; omega
          · cases hy; have := h.fresh x _ hx; omega
          · exact h.inj x y j hx hy
    · cases hs
  | decline a =>
    simp only [step] at hs
    split at hs
    · cases hs
      constructor <;> simp only [upd_apply]
      · exact h.paid
      · exact h.responded
      · exact h.visible
      · exact h.done
      · intro b x j hx; split at hx
        · cases hx
        · exact h.attemptAuth b x j hx
      · intro b x hx; split at hx
        · cases hx
        · exact h.attemptCommitted b x hx
      · intro b x s hx; split at hx
        · cases hx
        · exact h.attemptRecord b x s hx
      · exact h.fresh
      · exact h.inj
    · cases hs
  | commit a =>
    simp only [step] at hs
    split at hs
    · rename_i k i ha
      cases hs
      have hai := h.attemptAuth a k i ha
      have hget : ((st.session k).getD i) = i := by
        cases hsk : st.session k with
        | none => rfl
        | some j => have := h.paid k j hsk; simp_all
      constructor <;> simp only [upd_apply]
      · intro x j hx; split at hx
        · subst x; cases hx; rw [hget]; exact hai
        · exact h.paid x j hx
      · intro x hx; split
        · simp
        · exact h.responded x hx
      · intro x hx; split
        · simp
        · exact h.visible x hx
      · intro x hx; split
        · simp
        · split at hx
          · contradiction
          · exact h.done x hx
      · intro b x j hx; split at hx
        · cases hx
        · exact h.attemptAuth b x j hx
      · intro b x hx; split
        · simp
        · split at hx
          · cases hx; contradiction
          · exact h.attemptCommitted b x hx
      · intro b x s hx; split
        · simp
        · split at hx
          · cases hx; contradiction
          · exact h.attemptRecord b x s hx
      · exact h.fresh
      · exact h.inj
    · cases hs
  | respond a =>
    simp only [step] at hs
    split at hs
    · rename_i k ha
      cases hs
      constructor <;> simp only [upd_apply]
      · exact h.paid
      · intro x hx; split at hx
        · subst x; exact h.attemptCommitted a _ ha
        · exact h.responded x hx
      · exact h.visible
      · exact h.done
      · intro b x j hx; split at hx
        · cases hx
        · exact h.attemptAuth b x j hx
      · intro b x hx; split at hx
        · cases hx
        · exact h.attemptCommitted b x hx
      · intro b x s hx; split at hx
        · cases hx
        · exact h.attemptRecord b x s hx
      · exact h.fresh
      · exact h.inj
    · cases hs
  | crash a =>
    simp only [step] at hs
    cases hsa : st.attempts a with
    | none => simp [hsa] at hs
    | some p =>
      simp only [hsa, Option.map_some] at hs
      cases hs
      constructor <;> simp only [upd_apply]
      · exact h.paid
      · exact h.responded
      · exact h.visible
      · exact h.done
      · intro b x j hx; split at hx
        · cases hx
        · exact h.attemptAuth b x j hx
      · intro b x hx; split at hx
        · cases hx
        · exact h.attemptCommitted b x hx
      · intro b x s hx; split at hx
        · cases hx
        · exact h.attemptRecord b x s hx
      · exact h.fresh
      · exact h.inj
  | reconcile k =>
    simp only [step] at hs
    split at hs
    · cases hs
    · cases hs
    · rename_i sv i hnd hr hi
      cases hs
      have hget : ((st.session k).getD i) = i := by
        cases hsk : st.session k with
        | none => rfl
        | some j => have := h.paid k j hsk; simp_all
      constructor <;> simp only [upd_apply]
      · intro x j hx; split at hx
        · subst x; cases hx; rw [hget]; exact hi
        · exact h.paid x j hx
      · intro x hx; split
        · simp
        · exact h.responded x hx
      · intro x hx; split
        · simp
        · exact h.visible x hx
      · intro x hx; split
        · simp
        · split at hx
          · contradiction
          · exact h.done x hx
      · exact h.attemptAuth
      · intro b x hx; split
        · simp
        · exact h.attemptCommitted b x hx
      · intro b x s hx; split
        · simp
        · exact h.attemptRecord b x s hx
      · exact h.fresh
      · exact h.inj
    · rename_i sv hnd hr hi
      cases hs
      constructor <;> simp only [upd_apply]
      · exact h.paid
      · exact h.responded
      · intro x hx; split
        · simp
        · exact h.visible x hx
      · intro x hx; split at hx
        · cases hx
        · exact h.done x hx
      · exact h.attemptAuth
      · exact h.attemptCommitted
      · intro b x s hx; split
        · simp
        · exact h.attemptRecord b x s hx
      · exact h.fresh
      · exact h.inj

/-- The keyed design as a relational model: an enabled step's outcome is
its next state, any other op is refused. -/
def model : Tribrach.RelModel where
  State := State
  Inv := Inv
  Op := Op
  Err := Empty
  allowed op st out := match step op st with
    | some st' => out = .done st'
    | none => out = .refused

theorem model_preserves : model.Preserves := by
  intro op st out hinv hallowed
  simp only [model] at hallowed
  split at hallowed
  · rename_i st' hs
    subst hallowed
    exact step_preserves op st st' hinv hs
  · subst hallowed
    exact hinv

/-! ## Progress -/

/-- Reconcile each key in turn, skipping keys with nothing to settle. -/
def reconcileAll (ks : List Nat) (st : State) : State :=
  ks.foldl (fun st k => (step (.reconcile k) st).getD st) st

theorem reconcile_settles {st : State} (k : Nat) (h : Inv st) :
    let st' := (step (.reconcile k) st).getD st
    Inv st' ∧ (st'.record k = none ∨ st'.record k = some .done ∨ (st'.record k = some .failed ∧ st'.auth k = none)) ∧
      (∀ x, x ≠ k → st'.record x = st.record x ∧ st'.auth x = st.auth x ∧ (st.session x ≠ none → st'.session x ≠ none)) ∧
      (st'.auth k ≠ none → st'.session k ≠ none) := by
  intro st'
  have hinv : Inv st' := by
    cases hs : step (.reconcile k) st with
    | none => simp only [st', hs, Option.getD_none]; exact h
    | some s => simp only [st', hs, Option.getD_some]; exact step_preserves _ _ _ h hs
  refine ⟨hinv, ?_, ?_, ?_⟩
  · simp only [st', step]
    split <;> simp_all
  · intro x hx
    simp only [st', step]
    split <;> simp_all [upd_apply]
  · intro ha
    have hr : st'.record k ≠ none := hinv.visible k ha
    have : st'.record k = some .done := by
      simp only [st', step] at hr ha ⊢
      split <;> simp_all
    exact hinv.done k this

/-- What reconciling a key leaves: settled, with its authorization's
session stored if it has one. -/
def Settled (st : State) (k : Nat) : Prop :=
  (st.record k = none ∨ st.record k = some .done ∨ (st.record k = some .failed ∧ st.auth k = none)) ∧
    (st.auth k ≠ none → st.session k ≠ none)

theorem drain_go (ks done : List Nat) (st : State) (h : Inv st) (hdone : ∀ k ∈ done, Settled st k)
    (hcover : ∀ k, st.record k ≠ none → k ∈ done ∨ k ∈ ks) :
    let st' := reconcileAll ks st
    Inv st' ∧ (∀ k, st'.record k ≠ some .pending) ∧ (∀ k, st'.auth k ≠ none → st'.session k ≠ none) := by
  induction ks generalizing done st with
  | nil =>
    simp only [reconcileAll, List.foldl_nil]
    refine ⟨h, ?_, ?_⟩
    · intro k hk
      rcases hcover k (by simp [hk]) with hd | hd
      · rcases (hdone k hd).1 with h1 | h1 | ⟨h1, _⟩ <;> simp_all
      · simp at hd
    · intro k ha
      rcases hcover k (h.visible k ha) with hd | hd
      · exact (hdone k hd).2 ha
      · simp at hd
  | cons k ks ih =>
    simp only [reconcileAll, List.foldl_cons]
    have ⟨hinv, hset, hother, hsess⟩ := reconcile_settles k h
    apply ih (k :: done) _ hinv
    · intro x hx
      by_cases hxk : x = k
      · subst hxk; exact ⟨hset, hsess⟩
      · have hx' : x ∈ done := by simpa [hxk] using hx
        have ⟨hr, ha, hs⟩ := hother x hxk
        refine ⟨?_, ?_⟩
        · rw [hr, ha]; exact (hdone x hx').1
        · intro hn; rw [ha] at hn; exact hs ((hdone x hx').2 hn)
    · intro x hx
      by_cases hxk : x = k
      · subst hxk; exact Or.inl (by simp)
      · rw [(hother x hxk).1] at hx
        rcases hcover x hx with hd | hd
        · exact Or.inl (List.mem_cons_of_mem _ hd)
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact absurd rfl hxk
          · exact Or.inr hd

/-- **Progress**: once no attempt is running, reconciling every request
with a record leaves no request pending and every authorization with its
session. Assumes payments answers reconciliation's query and the
reconciler runs; nothing here says when. -/
theorem drain (ks : List Nat) (st : State) (h : Inv st) (hks : ∀ k, st.record k ≠ none → k ∈ ks) :
    let st' := reconcileAll ks st
    Inv st' ∧ (∀ k, st'.record k ≠ some .pending) ∧ (∀ k, st'.auth k ≠ none → st'.session k ≠ none) :=
  drain_go ks [] st h (by simp) (fun k hk => Or.inr (hks k hk))

end Keyed

/-! ## The counterexample, and the same schedules under the keyed design -/

/-- A worker stores the session, then crashes before answering; the client
retries. -/
def retryAfterCommit : List Op :=
  [.start 7, .authorize 0, .commit 0, .crash 0, .start 7, .authorize 1, .commit 1, .respond 1]

/-- A worker is authorized, then crashes before storing anything. -/
def crashAfterPay : List Op := [.start 7, .authorize 0, .crash 0]

/-- **The naive design charges a retried request twice** and stores two
sessions for it. -/
theorem naive_retry_charges_twice :
    (Naive.run retryAfterCommit).auths.length = 2 ∧
    ((Naive.run retryAfterCommit).sessions.filter (·.1 == 7)).length = 2 := by decide +kernel

/-- **The naive design leaves an authorization nothing records**: no
session, and no record a reconciler could find. -/
theorem naive_orphan_invisible :
    (Naive.run crashAfterPay).auths = [0] ∧ (Naive.run crashAfterPay).sessions = [] := by decide +kernel

/-- The keyed design on the same retry: one authorization, one session,
and the client's success. -/
theorem keyed_retry_once :
    (Keyed.run retryAfterCommit).nextAuth = 1 ∧ (Keyed.run retryAfterCommit).session 7 = some 0 ∧
    (Keyed.run retryAfterCommit).responded 7 = true := by decide +kernel

/-- The keyed design after a crash between paying and storing: the
request is pending, and reconciliation stores the session. -/
theorem keyed_orphan_reconciled :
    (Keyed.run crashAfterPay).record 7 = some .pending ∧
    (Keyed.run (crashAfterPay ++ [.reconcile 7])).session 7 = some 0 := by decide +kernel

end Parking.Recovery
