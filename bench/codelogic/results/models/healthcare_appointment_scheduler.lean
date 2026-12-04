import SpecKit

/-!
# healthcare_appointment_scheduler: `determine_appointment_decision` as rules

Python (model.py), in order:
  1. dead zone (720 ≤ time_slot ≤ 750 and 18 ≤ daily_count ≤ 20)  → waitlist
  2. emergency and no_show_count < 3                              → approved
  3. score = #{insurance_ok, slot_available, pre_auth_ok, no_show ≤ 2, days ≤ 90}
     score ≥ 3: approved if slot_available else waitlist; score = 2: waitlist; else rejected.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  insurance : String   -- verified | pending | denied | expired
  noShow : Int
  age : Int
  preAuthProvided : Bool
  priority : String    -- routine | urgent | emergency
  daysAhead : Int
  timeSlot : Int
  dailyCount : Int
  premium : Bool
  slotAvailable : Bool
  preAuthRequired : Bool
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { insurance := ← getStr j "insurance_status", noShow := ← getInt j "no_show_count",
         age := ← getInt j "patient_age", preAuthProvided := ← getBool j "pre_auth_provided",
         priority := ← getStr j "priority", daysAhead := ← getInt j "days_in_advance",
         timeSlot := ← getInt j "time_slot", dailyCount := ← getInt j "daily_count",
         premium := ← getBool j "provider_premium", slotAvailable := ← getBool j "slot_available",
         preAuthRequired := ← getBool j "pre_auth_required" }

def Input.toJson (i : Input) : Json := Json.mkObj [
  ("insurance_status", i.insurance), ("no_show_count", i.noShow), ("patient_age", i.age),
  ("pre_auth_provided", i.preAuthProvided), ("priority", i.priority), ("days_in_advance", i.daysAhead),
  ("time_slot", i.timeSlot), ("daily_count", i.dailyCount), ("provider_premium", i.premium),
  ("slot_available", i.slotAvailable), ("pre_auth_required", i.preAuthRequired)]

def deadZone (i : Input) : Bool := 720 ≤ i.timeSlot && i.timeSlot ≤ 750 && 18 ≤ i.dailyCount && i.dailyCount ≤ 20
def override_ (i : Input) : Bool := i.priority == "emergency" && i.noShow < 3
def insOk (i : Input) : Bool := i.insurance == "verified" || (i.insurance == "pending" && i.premium && i.age ≥ 65)
def preOk (i : Input) : Bool := !i.preAuthRequired || i.preAuthProvided
def nsOk (i : Input) : Bool := i.noShow ≤ 2
def daysOk (i : Input) : Bool := i.daysAhead ≤ 90
def score (i : Input) : Nat :=
  (insOk i).toNat + i.slotAvailable.toNat + (preOk i).toNat + (nsOk i).toNat + (daysOk i).toNat

def facts (i : Input) : List Fact :=
  when (deadZone i) (fact "dead_zone") ++
  when (override_ i) (fact "emergency_override") ++
  when (insOk i) (fact "insurance_ok") ++
  when i.slotAvailable (fact "slot") ++
  when (preOk i) (fact "pre_auth_ok") ++
  when (nsOk i) (fact "no_show_ok") ++
  when (daysOk i) (fact "days_ok") ++
  when (score i ≥ 3) (fact "quorum") ++
  when (score i == 2) (fact "borderline") ++
  when (score i ≤ 1) (fact "low_score")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 'if in_dead_zone': dead zone goes to waitlist", head := atom "waitlist", body := [atom "dead_zone"] },
  { name := "line 'if is_emergency_override': emergency (<3 no-shows) approved", head := atom "approved",
    body := [atom "emergency_override"], neg := [atom "dead_zone"] },
  { name := "line 'score >= 3': quorum and slot available approved", head := atom "approved",
    body := [atom "quorum", atom "slot"], neg := [atom "dead_zone", atom "emergency_override"] },
  { name := "line 'score >= 3': quorum but no slot waitlisted", head := atom "waitlist",
    body := [atom "quorum"], neg := [atom "dead_zone", atom "emergency_override", atom "slot"] },
  { name := "line 'score >= 2': borderline waitlisted", head := atom "waitlist",
    body := [atom "borderline"], neg := [atom "dead_zone", atom "emergency_override"] },
  { name := "line 'else': score <= 1 rejected", head := atom "rejected",
    body := [atom "low_score"], neg := [atom "dead_zone", atom "emergency_override"] }
]

def templates : Templates := [
  ("dead_zone", "the slot is 720-750 and the day has 18-20 appointments"),
  ("emergency_override", "priority is emergency and no-shows < 3"),
  ("insurance_ok", "insurance is acceptable (verified, or pending with premium provider and age ≥ 65)"),
  ("slot", "a slot is available"), ("pre_auth_ok", "pre-auth is not required or was provided"),
  ("no_show_ok", "no-shows ≤ 2"), ("days_ok", "booked ≤ 90 days ahead"),
  ("quorum", "at least 3 of the 5 conditions hold"), ("borderline", "exactly 2 of the 5 conditions hold"),
  ("low_score", "at most 1 of the 5 conditions holds"),
  ("approved", "the appointment is approved"), ("waitlist", "the appointment is waitlisted"),
  ("rejected", "the appointment is rejected")]

def model : SpecModel := { encode, rules, templates, decisions := ["approved", "waitlist", "rejected"] }

/-- The same function, written directly. 0 = approved, 1 = waitlist, 2 = rejected. -/
inductive R | approved | waitlist | rejected deriving Repr, DecidableEq

def direct (i : Input) : R :=
  if deadZone i then .waitlist
  else if override_ i then .approved
  else if score i ≥ 3 then (if i.slotAvailable then .approved else .waitlist)
  else if score i ≥ 2 then .waitlist
  else .rejected

/-! ## Q2: Routine + Pending insurance can be approved. -/

/-- Exact condition: routine, pending, outside the dead zone, slot available, and
score ≥ 3 (which, with the slot, needs 2 more of: insurance_ok, pre-auth ok, no-shows ≤ 2, days ≤ 90). -/
theorem routine_pending_approved_iff (i : Input) (hr : i.priority = "routine") (hp : i.insurance = "pending") :
    direct i = .approved ↔ (deadZone i = false ∧ i.slotAvailable = true ∧ score i ≥ 3) := by
  unfold direct override_
  simp [hr]
  repeat' split
  all_goals (try simp_all) <;> omega

/-- Witness: routine + pending is approved (non-premium, young, everything else fine). -/
theorem routine_pending_can_be_approved :
    ∃ i : Input, i.priority = "routine" ∧ i.insurance = "pending" ∧ direct i = .approved :=
  ⟨{ insurance := "pending", noShow := 0, age := 30, preAuthProvided := true, priority := "routine",
     daysAhead := 10, timeSlot := 600, dailyCount := 5, premium := false, slotAvailable := true,
     preAuthRequired := false }, rfl, rfl, by decide⟩

/-- Pending insurance is not itself acceptable for a non-premium provider or under 65. -/
theorem pending_not_ok_unless (i : Input) (h : i.insurance = "pending") (hok : insOk i = true) :
    i.premium = true ∧ i.age ≥ 65 := by
  unfold insOk at hok
  simp [h] at hok
  omega

/-- Even with insurance not acceptable, a routine pending patient is approved. -/
theorem routine_pending_approved_without_insurance :
    ∃ i : Input, i.priority = "routine" ∧ i.insurance = "pending" ∧ insOk i = false ∧ direct i = .approved :=
  ⟨{ insurance := "pending", noShow := 0, age := 30, preAuthProvided := true, priority := "routine",
     daysAhead := 10, timeSlot := 600, dailyCount := 5, premium := false, slotAvailable := true,
     preAuthRequired := false }, rfl, rfl, by decide, by decide⟩

/-- No slot and no emergency override: never approved (any priority/insurance). -/
theorem no_slot_no_override_never_approved (i : Input) (h : i.slotAvailable = false) (ho : override_ i = false) :
    direct i ≠ .approved := by
  unfold direct
  repeat' split
  all_goals (try simp_all) <;> omega

/-! ## Q3: Emergency with ≥ 3 no-shows. -/

/-- The override itself never fires with ≥ 3 no-shows. -/
theorem override_needs_few_noshows (i : Input) (h : i.noShow ≥ 3) : override_ i = false := by
  unfold override_
  have : ¬ i.noShow < 3 := by omega
  simp [this]

/-- The safety property "emergency with ≥3 no-shows is never approved" is FALSE: witness. -/
theorem emergency_many_noshows_can_be_approved :
    ∃ i : Input, i.priority = "emergency" ∧ i.noShow ≥ 3 ∧ direct i = .approved :=
  ⟨{ insurance := "verified", noShow := 3, age := 40, preAuthProvided := true, priority := "emergency",
     daysAhead := 5, timeSlot := 600, dailyCount := 5, premium := false, slotAvailable := true,
     preAuthRequired := false }, rfl, by decide, by decide⟩

/-- Exactly when: ≥3 no-shows (so no_show_ok is false) emergency is approved iff outside the dead zone,
a slot is available and the other 3 conditions (insurance, pre-auth, days) all hold... 
(slot + 2 of {insurance, pre-auth, days}) -/
theorem emergency_many_noshows_approved_iff (i : Input) (hp : i.priority = "emergency") (hn : i.noShow ≥ 3) :
    direct i = .approved ↔ (deadZone i = false ∧ i.slotAvailable = true ∧ score i ≥ 3) := by
  have ho := override_needs_few_noshows i hn
  have hns : nsOk i = false := by unfold nsOk; simp; omega
  unfold direct
  rw [ho]
  repeat' split
  all_goals (try simp_all) <;> omega

/-- Dead zone beats everything: an emergency with few no-shows in the dead zone is waitlisted, not approved. -/
theorem dead_zone_overrides_emergency (i : Input) (h : deadZone i = true) : direct i = .waitlist := by
  unfold direct; simp [h]

/-- Emergency with ≥3 no-shows is never approved without a slot. -/
theorem emergency_many_noshows_needs_slot (i : Input) (hp : i.priority = "emergency") (hn : i.noShow ≥ 3)
    (h : direct i = .approved) : i.slotAvailable = true := by
  have := (emergency_many_noshows_approved_iff i hp hn).1 h
  exact this.2.1
