import Parking.Meters

/-!
# Persisted parking sessions

The DTO example proves things about `Meters.start`'s answer: a started
session was paid for and runs exactly the minutes asked. Here the answer is
also written down. The persisted state is two tables' worth of records:
authorizations from payments, and sessions that each point at one.

`persist` runs `Meters.start` and, when it starts a session, records the
authorization and the session together, refusing to record an id that is
already there. The invariants say what every persisted session must
satisfy, whatever happened before:

* **paid**: an authorization with the session's amount and currency exists;
* **priced**: the zone is known, the length is a valid one, the session
  ends that many minutes after it starts, and the charge is the zone's rate
  for that length, in CAD;
* **ids**: session ids are unique, authorization ids are unique, and no
  authorization backs two sessions.

Only `persist` changes the state. Payment authorization is not payment
capture or settlement: nothing here says money moved.
-/

namespace Parking.Store

open Meters Payments

structure Session where
  id : String
  zone : String
  plate : String
  startsAt : Int
  expiresAt : Int
  charged : Nat
  currency : String
  auth : String
  deriving DecidableEq, Repr

structure Auth where
  id : String
  amount : Nat
  currency : String
  deriving DecidableEq, Repr

structure State where
  sessions : List Session := []
  auths : List Auth := []
  deriving Repr

def Session.paid (st : State) (s : Session) : Prop :=
  ∃ a ∈ st.auths, a.id = s.auth ∧ a.amount = s.charged ∧ a.currency = s.currency

def Session.priced (s : Session) : Prop :=
  ∃ rate m, rate? s.zone = some rate ∧ validMinutes m ∧ s.expiresAt = s.startsAt + 60 * m ∧
    s.charged = charge rate m ∧ s.currency = "CAD"

structure Inv (st : State) : Prop where
  paid : ∀ s ∈ st.sessions, s.paid st
  priced : ∀ s ∈ st.sessions, s.priced
  ids : (st.sessions.map (·.id)).Nodup
  authIds : (st.auths.map (·.id)).Nodup
  oneEach : (st.sessions.map (·.auth)).Nodup

theorem inv_empty : Inv {} := ⟨by simp, by simp, by simp, by simp, by simp⟩

/-- Record a started session, given the authorization payments gave. -/
def record (r : StartRequest) (st : State) (sid : String) (a b : Int) (c : Nat) (aid : String) :
    StartResponse × State :=
  if st.sessions.any (·.id == sid) || st.auths.any (·.id == aid) then
    (.rejected "already recorded", st)
  else
    (.started sid a b c,
      { sessions := st.sessions ++ [⟨sid, r.zone, r.plate, a, b, c, "CAD", aid⟩]
        auths := st.auths ++ [⟨aid, c, "CAD"⟩] })

/-- Start a session and write it down. Payments is asked once, by
`Meters.start`; `e.pay` is deterministic, so asking again gives the same
authorization id. -/
def persist (e : Env) (r : StartRequest) (st : State) : StartResponse × State :=
  match start e r with
  | .started sid a b c =>
    match e.pay ⟨c, "CAD", e.token⟩ with
    | .authorized aid _ => record r st sid a b c aid
    | .declined why => (.rejected why, st)
  | .rejected why => (.rejected why, st)

/-- What `start` knows when it starts a session: the zone's rate and the
charge for the minutes asked. -/
theorem start_priced {e r s a b c} (h : start e r = .started s a b c) :
    ∃ rate, rate? r.zone = some rate ∧ c = charge rate r.minutes := by
  unfold start at h
  split at h
  · cases h
  · rename_i rate hr
    dsimp only at h
    split at h
    · split at h
      · cases h; exact ⟨rate, hr, rfl⟩
      · cases h
    · cases h

theorem start_id {e r s a b c} (h : start e r = .started s a b c) : s = e.sessionId := by
  unfold start at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h

/-! ## The state only grows by `record` -/

theorem record_new {r st sid a b c aid} (hs : ¬ st.sessions.any (·.id == sid) = true)
    (ha : ¬ st.auths.any (·.id == aid) = true) :
    record r st sid a b c aid = (.started sid a b c,
      { sessions := st.sessions ++ [⟨sid, r.zone, r.plate, a, b, c, "CAD", aid⟩]
        auths := st.auths ++ [⟨aid, c, "CAD"⟩] }) := by
  simp [record, hs, ha]

theorem record_old {r st sid a b c aid}
    (h : st.sessions.any (·.id == sid) = true ∨ st.auths.any (·.id == aid) = true) :
    record r st sid a b c aid = (.rejected "already recorded", st) := by
  rcases h with h | h <;> simp [record, h]

/-- **Every persisted session is paid for and priced, and ids are unique**,
after any request, given the wire decoder's check on the minutes. -/
theorem persist_preserves (e : Env) (r : StartRequest) (st : State) (hinv : Inv st)
    (hm : validMinutes r.minutes) : Inv (persist e r st).2 := by
  unfold persist
  split
  · rename_i sid a b c hstart
    have ⟨id, hpay⟩ := started_is_paid hstart
    have ⟨rate, hrate, hc⟩ := start_priced hstart
    have ⟨ha, hb⟩ := expiry_exact hstart
    rw [hpay]
    dsimp only
    by_cases hs : st.sessions.any (·.id == sid) = true
    · rw [record_old (Or.inl hs)]; exact hinv
    by_cases hau : st.auths.any (·.id == id) = true
    · rw [record_old (Or.inr hau)]; exact hinv
    rw [record_new hs hau]
    have hsid : sid ∉ st.sessions.map (·.id) := by simpa using hs
    have haid : id ∉ st.auths.map (·.id) := by simpa using hau
    -- the new authorization backs no old session: old sessions' authorizations are recorded
    have hnot : id ∉ st.sessions.map (·.auth) := by
      intro hmem
      obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨x, hx, hxid, _⟩ := hinv.paid s hsm
      exact haid (List.mem_map.mpr ⟨x, hx, hxid⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s hsm
      simp only [List.mem_append, List.mem_singleton] at hsm
      rcases hsm with hsm | rfl
      · obtain ⟨x, hx, h1, h2, h3⟩ := hinv.paid s hsm
        exact ⟨x, List.mem_append_left _ hx, h1, h2, h3⟩
      · exact ⟨⟨id, c, "CAD"⟩, by simp, rfl, rfl, rfl⟩
    · intro s hsm
      simp only [List.mem_append, List.mem_singleton] at hsm
      rcases hsm with hsm | rfl
      · exact hinv.priced s hsm
      · exact ⟨rate, r.minutes, hrate, hm, by simp [ha, hb], hc, rfl⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      exact List.nodup_append.mpr ⟨hinv.ids, by simp, by simpa using hsid⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      exact List.nodup_append.mpr ⟨hinv.authIds, by simp, by simpa using haid⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      exact List.nodup_append.mpr ⟨hinv.oneEach, by simp, by simpa using hnot⟩
  · exact hinv

/-- **A request that isn't started writes nothing.** -/
theorem persist_rejected_keeps (e : Env) (r : StartRequest) (st : State) (why : String)
    (h : (persist e r st).1 = .rejected why) : (persist e r st).2 = st := by
  unfold persist at *
  cases hs : start e r with
  | rejected w => rfl
  | started sid a b c =>
    rw [hs] at h
    dsimp only
    cases hp : e.pay ⟨c, "CAD", e.token⟩ with
    | declined w => simp
    | authorized aid amt =>
      simp only [hp] at h ⊢
      unfold record at h ⊢
      split <;> simp_all

/-- **A started answer means the session is stored**, with the charge and
expiry the answer gave. -/
theorem persist_started_stored (e : Env) (r : StartRequest) (st : State) {sid a b c}
    (h : (persist e r st).1 = .started sid a b c) :
    ∃ s ∈ (persist e r st).2.sessions, s.id = sid ∧ s.startsAt = a ∧ s.expiresAt = b ∧ s.charged = c := by
  unfold persist at *
  cases hs : start e r with
  | rejected w => rw [hs] at h; cases h
  | started sid' a' b' c' =>
    rw [hs] at h
    dsimp only
    cases hp : e.pay ⟨c', "CAD", e.token⟩ with
    | declined w => simp [hp] at h
    | authorized aid amt =>
      simp only [hp] at h ⊢
      unfold record at h ⊢
      split
      · simp_all
      · rename_i hn
        simp only [hn, Bool.false_eq_true, ite_false] at h
        cases h
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, rfl, rfl⟩

/-- Run requests in order from an empty store. -/
def runAll (reqs : List (Env × StartRequest)) : List StartResponse × State :=
  reqs.foldl (fun (out, st) (e, r) => let (resp, st') := persist e r st; (out ++ [resp], st')) ([], {})

theorem runAll_inv (reqs : List (Env × StartRequest)) (hm : ∀ p ∈ reqs, validMinutes p.2.minutes) :
    Inv (runAll reqs).2 := by
  unfold runAll
  suffices ∀ (acc : List StartResponse × State), Inv acc.2 → ∀ rs : List (Env × StartRequest),
      (∀ p ∈ rs, validMinutes p.2.minutes) →
      Inv (rs.foldl (fun (out, st) (e, r) => let (resp, st') := persist e r st; (out ++ [resp], st')) acc).2 from
    this ([], {}) inv_empty reqs hm
  intro acc hacc rs
  induction rs generalizing acc with
  | nil => intro _; exact hacc
  | cons p ps ih =>
    intro hps
    simp only [List.foldl_cons]
    apply ih
    · exact persist_preserves p.1 p.2 acc.2 hacc (hps p (by simp))
    · intro q hq; exact hps q (by simp [hq])

end Parking.Store
