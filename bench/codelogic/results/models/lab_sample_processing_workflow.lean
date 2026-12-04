import SpecKit

/-!
# lab_sample_processing_workflow: `determine_processing_decision`

Temperature is modelled in tenths of a degree (`temp_x10`), so 8.1 °C is 81 and
the strict/non-strict edges of the dead zone (0 <= t < 2, 8 < t <= 10) are exact.
Contamination levels and sample types are strings, as in the enum values.

Python order of checks:
 1. dead zone (refrigerated and 0<=t<2 or 8<t<=10)  -> quarantine
 2. high priority and clearance >= 4                -> approved
 3. quorum score of 5 conditions: >=3 and contamination ok -> approved,
    >=3 and contamination HIGH -> quarantine, ==2 -> quarantine, else rejected.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  sampleType : String
  time : Int
  refrigerated : Bool
  tempX10 : Int
  loc : String
  equip : String
  clearance : Int
  equipAvail : Bool
  highPriority : Bool
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { sampleType := ← getStr j "sample_type", time := ← getInt j "time_since_received",
         refrigerated := ← getBool j "refrigerated_sample", tempX10 := ← getInt j "temp_x10",
         loc := ← getStr j "location_contamination", equip := ← getStr j "equipment_contamination",
         clearance := ← getInt j "user_clearance", equipAvail := ← getBool j "equipment_available",
         highPriority := ← getBool j "high_priority" }

def Input.toJson (i : Input) : Json := Json.mkObj [("sample_type", i.sampleType),
  ("time_since_received", i.time), ("refrigerated_sample", i.refrigerated), ("temp_x10", i.tempX10),
  ("location_contamination", i.loc), ("equipment_contamination", i.equip),
  ("user_clearance", i.clearance), ("equipment_available", i.equipAvail),
  ("high_priority", i.highPriority)]

def requiredClearance (s : String) : Int :=
  if s = "biological" then 3 else if s = "chemical" then 4
  else if s = "environmental" then 2 else 5

/-- combined contamination is HIGH iff the sample base, location or equipment is HIGH -/
def contamHigh (i : Input) : Bool :=
  i.sampleType == "chemical" || i.sampleType == "unknown" || i.loc == "high" || i.equip == "high"

def deadZone (i : Input) : Bool :=
  i.refrigerated && ((0 ≤ i.tempX10 && i.tempX10 < 20) || (80 < i.tempX10 && i.tempX10 ≤ 100))

def priorityOverride (i : Input) : Bool := i.highPriority && i.clearance ≥ 4

def tempOk (i : Input) : Bool :=
  if i.refrigerated then 20 ≤ i.tempX10 && i.tempX10 ≤ 80 else 180 ≤ i.tempX10 && i.tempX10 ≤ 250

def score (i : Input) : Nat :=
  (if i.clearance ≥ requiredClearance i.sampleType then 1 else 0) +
  (if i.equipAvail then 1 else 0) + (if tempOk i then 1 else 0) +
  (if i.time ≤ 720 then 1 else 0) + (if contamHigh i then 0 else 1)

def facts (i : Input) : List Fact :=
  when (deadZone i) (fact "dead_zone") ++
  when (priorityOverride i) (fact "priority_override") ++
  when (contamHigh i) (fact "contam_high") ++
  when (score i ≥ 3) (fact "score_ge3") ++
  when (score i == 2) (fact "score_eq2") ++
  when (score i ≤ 1) (fact "score_le1")

def encode (j : Json) : Except String (List Fact) := do
  let i ← Input.ofJson j
  if !(["biological", "chemical", "environmental", "unknown"].contains i.sampleType) then
    throw s!"bad sample_type {i.sampleType}"
  pure (facts i)

def rules : List Rule := [
  { name := "dead zone -> quarantine", head := atom "quarantine", body := [atom "dead_zone"] },
  { name := "priority override -> approved", head := atom "approved", body := [atom "priority_override"],
    neg := [atom "dead_zone"] },
  { name := "quorum >=3 and contamination not HIGH -> approved", head := atom "approved",
    body := [atom "score_ge3"], neg := [atom "dead_zone", atom "priority_override", atom "contam_high"] },
  { name := "quorum >=3 but contamination HIGH -> quarantine", head := atom "quarantine",
    body := [atom "score_ge3", atom "contam_high"], neg := [atom "dead_zone", atom "priority_override"] },
  { name := "score == 2 -> quarantine", head := atom "quarantine", body := [atom "score_eq2"],
    neg := [atom "dead_zone", atom "priority_override"] },
  { name := "score <= 1 -> rejected", head := atom "rejected", body := [atom "score_le1"],
    neg := [atom "dead_zone", atom "priority_override"] }
]

def templates : Templates := [("dead_zone", "refrigerated and temperature in 0-2 or 8-10 °C dead zone"),
  ("priority_override", "high priority and clearance >= 4"),
  ("contam_high", "combined contamination is HIGH"),
  ("score_ge3", "at least 3 of 5 safety conditions hold"),
  ("score_eq2", "exactly 2 of 5 safety conditions hold"),
  ("score_le1", "at most 1 of 5 safety conditions holds"),
  ("approved", "processing is approved"), ("quarantine", "the sample is quarantined"),
  ("rejected", "processing is rejected")]

def model : SpecModel := { encode, rules, templates, decisions := ["approved", "quarantine", "rejected"] }

/-- The same function, written directly. -/
def direct (i : Input) : String :=
  if deadZone i then "quarantine"
  else if priorityOverride i then "approved"
  else if score i ≥ 3 then (if contamHigh i then "quarantine" else "approved")
  else if score i ≥ 2 then "quarantine"
  else "rejected"

/-- Q3: a refrigerated sample in the dead zone is never approved (any inputs at all). -/
theorem dead_zone_never_approved (i : Input) (h : deadZone i = true) : direct i = "quarantine" := by
  unfold direct; simp [h]

/-- Q3, stated on the raw temperatures. -/
theorem dead_zone_temps_never_approved (i : Input) (hr : i.refrigerated = true)
    (ht : (0 ≤ i.tempX10 ∧ i.tempX10 < 20) ∨ (80 < i.tempX10 ∧ i.tempX10 ≤ 100)) :
    direct i ≠ "approved" := by
  have : deadZone i = true := by
    unfold deadZone; rcases ht with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [hr, a, b]
  unfold direct; simp [this]

/-- Q2: a chemical sample is approved only through the priority override (and never in the dead zone). -/
theorem chemical_approved_iff (i : Input) (hc : i.sampleType = "chemical") :
    direct i = "approved" ↔ (deadZone i = false ∧ i.highPriority = true ∧ i.clearance ≥ 4) := by
  have hh : contamHigh i = true := by simp [contamHigh, hc]
  unfold direct priorityOverride
  by_cases hd : deadZone i = true <;> by_cases hp : i.highPriority = true <;>
    by_cases hcl : i.clearance ≥ 4 <;> simp_all <;> split <;> simp_all <;> split <;> simp_all

/-- Same for unknown samples (also HIGH base contamination). -/
theorem unknown_approved_iff (i : Input) (hc : i.sampleType = "unknown") :
    direct i = "approved" ↔ (deadZone i = false ∧ i.highPriority = true ∧ i.clearance ≥ 4) := by
  have hh : contamHigh i = true := by simp [contamHigh, hc]
  unfold direct priorityOverride
  by_cases hd : deadZone i = true <;> by_cases hp : i.highPriority = true <;>
    by_cases hcl : i.clearance ≥ 4 <;> simp_all <;> split <;> simp_all <;> split <;> simp_all

/-- Without the priority override, chemical samples are never approved. -/
theorem chemical_needs_override (i : Input) (hc : i.sampleType = "chemical")
    (h : direct i = "approved") : priorityOverride i = true := by
  have := (chemical_approved_iff i hc).1 h
  simp [priorityOverride, this.2.1, this.2.2]
