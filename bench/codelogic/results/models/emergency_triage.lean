import SpecKit

/-!
# emergency_triage.determine_esi as a Tribrach model

Inputs are the seven enums of `model.py`, given in JSON as lower-case names
(`"critical_low"`, `"severe"`, `"helicopter"`, ...). `encode` computes every
condition the code tests as a given fact; each `return` or assignment is a rule
named after its branch. `direct` mirrors the Python helper by helper
(initial ESI, risk upgrade, arrival upgrade), and the theorems are about it.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive VC | critLow | low | normal | high | critHigh deriving DecidableEq, Repr, Inhabited
inductive Pain | none | mild | moderate | severe | excruciating deriving DecidableEq, Repr, Inhabited
inductive Age | infant | child | adult | elderly | veryElderly deriving DecidableEq, Repr, Inhabited
inductive Arr | ambulatory | wheelchair | stretcher | ambulance | helicopter deriving DecidableEq, Repr, Inhabited
inductive Res | none | single | multiple | complex deriving DecidableEq, Repr, Inhabited

def VC.names : List (String × VC) :=
  [("critical_low", .critLow), ("low", .low), ("normal", .normal), ("high", .high), ("critical_high", .critHigh)]
def Pain.names : List (String × Pain) :=
  [("no_pain", .none), ("mild", .mild), ("moderate", .moderate), ("severe", .severe), ("excruciating", .excruciating)]
def Age.names : List (String × Age) :=
  [("infant", .infant), ("child", .child), ("adult", .adult), ("elderly", .elderly), ("very_elderly", .veryElderly)]
def Arr.names : List (String × Arr) :=
  [("ambulatory", .ambulatory), ("wheelchair", .wheelchair), ("stretcher", .stretcher), ("ambulance", .ambulance), ("helicopter", .helicopter)]

def pick {α} (names : List (String × α)) (j : Json) (k : String) : Except String α := do
  let s ← getStr j k
  match names.lookup s with
  | some a => pure a
  | none => throw s!"unknown value {s} for {k}"

def nameOf {α} [DecidableEq α] (names : List (String × α)) (a : α) : String :=
  match names.find? (fun p => p.2 = a) with
  | some p => p.1
  | none => "?"

structure Input where
  bp : VC
  hr : VC
  resp : VC
  o2 : VC
  pain : Pain
  age : Age
  arrival : Arr
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { bp := ← pick VC.names j "bp", hr := ← pick VC.names j "hr", resp := ← pick VC.names j "resp",
         o2 := ← pick VC.names j "o2", pain := ← pick Pain.names j "pain", age := ← pick Age.names j "age",
         arrival := ← pick Arr.names j "arrival" }

def Input.toJson (i : Input) : Json := Json.mkObj
  [("bp", nameOf VC.names i.bp), ("hr", nameOf VC.names i.hr), ("resp", nameOf VC.names i.resp),
   ("o2", nameOf VC.names i.o2), ("pain", nameOf Pain.names i.pain), ("age", nameOf Age.names i.age),
   ("arrival", nameOf Arr.names i.arrival)]

/-! ## The Python, helper by helper -/

def isCrit (v : VC) : Bool := v == .critLow || v == .critHigh

def hasCritical (i : Input) : Bool := isCrit i.bp || isCrit i.hr || isCrit i.resp || isCrit i.o2

def abnormal (i : Input) : Nat :=
  (if i.bp != .normal then 1 else 0) + (if i.hr != .normal then 1 else 0) +
  (if i.resp != .normal then 1 else 0) + (if i.o2 != .normal then 1 else 0)

def quorum (i : Input) : Bool :=
  let c1 := i.pain == .severe || i.pain == .excruciating
  let c2 := i.age == .infant || i.age == .veryElderly
  let c3 := i.arrival == .ambulance || i.arrival == .helicopter
  let c4 := abnormal i ≥ 2
  ((if c1 then 1 else 0) + (if c2 then 1 else 0) + (if c3 then 1 else 0) + (if c4 then 1 else 0) : Nat) ≥ 2

def deadZone (i : Input) : Bool :=
  let oneBorderline := ((i.bp == .low || i.bp == .high) && i.hr == .normal) ||
                       (i.bp == .normal && (i.hr == .low || i.hr == .high))
  oneBorderline && i.pain == .moderate && (i.age == .child || i.age == .adult)

/-- ESI level as a number 1..5. -/
def predictResources (esi : Nat) (pain : Pain) (arr : Arr) : Res :=
  if esi == 1 then .complex
  else if esi == 2 then
    (if arr == .ambulance || arr == .helicopter then .multiple
     else if pain == .severe then .multiple else .single)
  else if esi == 3 then .multiple
  else if esi == 4 then .single
  else .none

def arrivalUpgrade (base : Nat) (arr : Arr) (ab : Nat) : Nat :=
  if arr == .helicopter && !(ab == 0) then
    (if base == 5 then 4 else if base == 4 then 3 else if base == 3 then 2 else base)
  else base

def initialEsi (ab : Nat) : Nat := if ab ≥ 3 then 2 else if ab == 2 then 3 else if ab == 1 then 4 else 5

structure Out where
  esi : Nat
  immediate : Bool
  highRisk : Bool
  res : Res
  upgraded : Bool
deriving Repr, DecidableEq

def direct (i : Input) : Out :=
  if deadZone i then ⟨3, false, false, .multiple, false⟩
  else if hasCritical i then ⟨1, true, true, .complex, false⟩
  else
    let ab := abnormal i
    let initial := initialEsi ab
    let afterRisk := if quorum i && initial != 2 then 2 else initial
    let final := arrivalUpgrade afterRisk i.arrival ab
    ⟨final, false, final == 2 || final == 3, predictResources final i.pain i.arrival, final != initial⟩

/-! ## The rules -/

def facts (i : Input) : List Fact :=
  when (deadZone i) (fact "dead_zone") ++
  when (hasCritical i) (fact "critical") ++
  when (!deadZone i && !hasCritical i) (fact "scored") ++
  when (abnormal i ≥ 3) (fact "ab3") ++
  when (abnormal i == 2) (fact "ab2") ++
  when (abnormal i == 1) (fact "ab1") ++
  when (abnormal i == 0) (fact "ab0") ++
  when (quorum i) (fact "quorum") ++
  when (i.arrival == .helicopter) (fact "helicopter") ++
  when (i.arrival == .ambulance || i.arrival == .helicopter) (fact "amb_or_heli") ++
  when (i.pain == .severe) (fact "pain_severe")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  -- dead zone, checked first
  { name := "dead zone returns ESI_3", head := atom "esi_3", body := [atom "dead_zone"] },
  -- critical vitals
  { name := "critical vital returns ESI_1", head := atom "esi_1", body := [atom "critical"], neg := [atom "dead_zone"] },
  { name := "critical vital returns ESI_1", head := atom "immediate_intervention", body := [atom "critical"], neg := [atom "dead_zone"] },
  { name := "critical vital returns ESI_1", head := atom "high_risk_situation", body := [atom "critical"], neg := [atom "dead_zone"] },
  -- 3+ abnormal: initial ESI_2, quorum changes nothing, helicopter cannot move ESI_2
  { name := "3+ abnormal vitals: ESI_2", head := atom "esi_2", body := [atom "scored", atom "ab3"] },
  -- exactly 2 abnormal: initial ESI_3
  { name := "2 abnormal, high-risk quorum: upgraded to ESI_2", head := atom "esi_2", body := [atom "scored", atom "ab2", atom "quorum"] },
  { name := "2 abnormal, high-risk quorum: upgraded to ESI_2", head := atom "upgraded", body := [atom "scored", atom "ab2", atom "quorum"] },
  { name := "2 abnormal, no quorum, helicopter: upgraded to ESI_2", head := atom "esi_2", body := [atom "scored", atom "ab2", atom "helicopter"], neg := [atom "quorum"] },
  { name := "2 abnormal, no quorum, helicopter: upgraded to ESI_2", head := atom "upgraded", body := [atom "scored", atom "ab2", atom "helicopter"], neg := [atom "quorum"] },
  { name := "2 abnormal, no quorum, no helicopter: ESI_3", head := atom "esi_3", body := [atom "scored", atom "ab2"], neg := [atom "quorum", atom "helicopter"] },
  -- exactly 1 abnormal: initial ESI_4
  { name := "1 abnormal, high-risk quorum: upgraded to ESI_2", head := atom "esi_2", body := [atom "scored", atom "ab1", atom "quorum"] },
  { name := "1 abnormal, high-risk quorum: upgraded to ESI_2", head := atom "upgraded", body := [atom "scored", atom "ab1", atom "quorum"] },
  { name := "1 abnormal, no quorum, helicopter: upgraded to ESI_3", head := atom "esi_3", body := [atom "scored", atom "ab1", atom "helicopter"], neg := [atom "quorum"] },
  { name := "1 abnormal, no quorum, helicopter: upgraded to ESI_3", head := atom "upgraded", body := [atom "scored", atom "ab1", atom "helicopter"], neg := [atom "quorum"] },
  { name := "1 abnormal, no quorum, no helicopter: ESI_4", head := atom "esi_4", body := [atom "scored", atom "ab1"], neg := [atom "quorum", atom "helicopter"] },
  -- 0 abnormal: initial ESI_5, helicopter upgrade suppressed (stable vitals)
  { name := "0 abnormal, high-risk quorum: upgraded to ESI_2", head := atom "esi_2", body := [atom "scored", atom "ab0", atom "quorum"] },
  { name := "0 abnormal, high-risk quorum: upgraded to ESI_2", head := atom "upgraded", body := [atom "scored", atom "ab0", atom "quorum"] },
  { name := "0 abnormal, no quorum: ESI_5 (helicopter upgrade suppressed)", head := atom "esi_5", body := [atom "scored", atom "ab0"], neg := [atom "quorum"] },
  -- flags and resources derived from the final level (scored path only)
  { name := "high_risk_situation = final ESI in {2,3}", head := atom "high_risk_situation", body := [atom "scored", atom "esi_2"] },
  { name := "high_risk_situation = final ESI in {2,3}", head := atom "high_risk_situation", body := [atom "scored", atom "esi_3"] },
  { name := "ESI_2, ambulance/helicopter: multiple resources", head := atom "res_multiple", body := [atom "scored", atom "esi_2", atom "amb_or_heli"] },
  { name := "ESI_2, severe pain: multiple resources", head := atom "res_multiple", body := [atom "scored", atom "esi_2", atom "pain_severe"], neg := [atom "amb_or_heli"] },
  { name := "ESI_2, otherwise: single resource", head := atom "res_single", body := [atom "scored", atom "esi_2"], neg := [atom "amb_or_heli", atom "pain_severe"] },
  { name := "ESI_3: multiple resources", head := atom "res_multiple", body := [atom "scored", atom "esi_3"] },
  { name := "ESI_4: single resource", head := atom "res_single", body := [atom "scored", atom "esi_4"] },
  { name := "ESI_5: no resources", head := atom "res_none", body := [atom "scored", atom "esi_5"] },
  { name := "dead zone: multiple resources", head := atom "res_multiple", body := [atom "dead_zone"] },
  { name := "critical vital: complex resources", head := atom "res_complex", body := [atom "critical"], neg := [atom "dead_zone"] }
]

def templates : Templates := [
  ("dead_zone", "the dead zone applies (one borderline bp/hr, moderate pain, child or adult)"),
  ("critical", "a vital sign is critical"),
  ("scored", "neither dead zone nor critical vital applies, so the abnormal-count path runs"),
  ("ab3", "3 or more vitals are abnormal"), ("ab2", "exactly 2 vitals are abnormal"),
  ("ab1", "exactly 1 vital is abnormal"), ("ab0", "no vital is abnormal"),
  ("quorum", "at least 2 of 4 high-risk conditions hold"),
  ("helicopter", "the patient arrived by helicopter"),
  ("amb_or_heli", "the patient arrived by ambulance or helicopter"),
  ("pain_severe", "pain is exactly severe"),
  ("esi_1", "the final level is ESI_1"), ("esi_2", "the final level is ESI_2"), ("esi_3", "the final level is ESI_3"),
  ("esi_4", "the final level is ESI_4"), ("esi_5", "the final level is ESI_5"),
  ("immediate_intervention", "immediate_intervention is true"),
  ("high_risk_situation", "high_risk_situation is true"),
  ("upgraded", "upgrade_from_initial is true"),
  ("res_complex", "resources: complex"), ("res_multiple", "resources: multiple"),
  ("res_single", "resources: single"), ("res_none", "resources: none")]

def model : SpecModel where
  encode := encode
  rules := rules
  templates := templates
  decisions := ["esi_1", "esi_2", "esi_3", "esi_4", "esi_5", "immediate_intervention", "high_risk_situation",
                "upgraded", "res_complex", "res_multiple", "res_single", "res_none"]

/-! ## Theorems (about `direct`, the transcription of the Python) -/

/-- Critical vital, not in the dead zone: always ESI_1 (no upgrade/downgrade can touch it). -/
theorem critical_esi1 (i : Input) (hc : hasCritical i = true) (hd : deadZone i = false) : (direct i).esi = 1 := by
  unfold direct; simp [hc, hd]

/-- The safety property as stated is FALSE: critical vitals do not always give ESI_1. -/
theorem critical_not_always_esi1 : ¬ ∀ i : Input, hasCritical i = true → (direct i).esi = 1 := by
  intro h
  have := h ⟨.low, .normal, .critLow, .normal, .moderate, .adult, .ambulatory⟩ (by decide)
  revert this; decide

/-- Exactly when a critical vital fails to give ESI_1: only through the dead zone. -/
theorem critical_esi1_iff (i : Input) (hc : hasCritical i = true) : (direct i).esi = 1 ↔ deadZone i = false := by
  unfold direct; cases hd : deadZone i <;> simp [hc]

/-- In the dead zone, the critical vital must be resp or o2 (bp/hr are never critical there). -/
theorem dead_zone_critical_is_resp_or_o2 (i : Input) (hd : deadZone i = true) :
    isCrit i.bp = false ∧ isCrit i.hr = false := by
  unfold deadZone at hd
  cases h1 : i.bp <;> cases h2 : i.hr <;> simp [h1, h2, isCrit] at hd ⊢

theorem upg_ge (b : Nat) (arr : Arr) (ab : Nat) (hb : 2 ≤ b) : 2 ≤ arrivalUpgrade b arr ab := by
  unfold arrivalUpgrade
  split
  · repeat' split
    all_goals omega
  · exact hb

theorem initial_ge (ab : Nat) : 2 ≤ initialEsi ab := by
  unfold initialEsi; repeat' split
  all_goals omega

/-- ESI_1 is only produced by the critical branch. -/
theorem esi1_only_if_critical (i : Input) : (direct i).esi = 1 → hasCritical i = true := by
  intro h
  by_cases hc : hasCritical i = true
  · exact hc
  · exfalso
    by_cases hd : deadZone i = true
    · simp [direct, hd] at h
    · simp only [direct, hd, hc, ite_false, Bool.false_eq_true] at h
      have h1 := initial_ge (abnormal i)
      have h2 : 2 ≤ (if quorum i && initialEsi (abnormal i) != 2 then 2 else initialEsi (abnormal i)) := by
        split <;> omega
      have := upg_ge _ i.arrival (abnormal i) h2
      omega

/-- Q2: an initial ESI_4/ESI_5 patient (≤ 1 abnormal vital) reaches ESI_2 exactly when the quorum holds
    (not dead zone, no critical vital), whatever the arrival mode. -/
theorem low_acuity_to_esi2 (i : Input) (hd : deadZone i = false) (hc : hasCritical i = false)
    (hab : abnormal i ≤ 1) : (direct i).esi = 2 ↔ quorum i = true := by
  unfold direct
  simp only [hd, hc]
  have : abnormal i = 0 ∨ abnormal i = 1 := by omega
  rcases this with h | h <;> cases hq : quorum i <;> cases i.arrival <;> simp [h, hq, arrivalUpgrade, initialEsi]

/-- With ≤ 1 abnormal vital the quorum comes from two of pain / age / arrival (c4 cannot hold). -/
theorem quorum_low_acuity (i : Input) (hab : abnormal i ≤ 1) :
    quorum i = true ↔
      (((i.pain == .severe || i.pain == .excruciating) && (i.age == .infant || i.age == .veryElderly)) ||
       ((i.pain == .severe || i.pain == .excruciating) && (i.arrival == .ambulance || i.arrival == .helicopter)) ||
       ((i.age == .infant || i.age == .veryElderly) && (i.arrival == .ambulance || i.arrival == .helicopter))) = true := by
  unfold quorum
  have : ¬ (abnormal i ≥ 2) := by omega
  simp only [this]
  cases i.pain <;> cases i.age <;> cases i.arrival <;> simp

/-- Helicopter + exactly 2 abnormal vitals always meets the quorum (arrival + 2 abnormal), so the
    "no quorum, helicopter, 3→2" arrival upgrade can never fire. -/
theorem heli_two_abnormal_has_quorum (i : Input) (h : i.arrival = .helicopter) (hab : abnormal i = 2) :
    quorum i = true := by
  unfold quorum; simp [h, hab]

/-- The helicopter arrival upgrade changes the outcome only for exactly 1 abnormal vital without quorum
    (ESI_4 → ESI_3); never with 0 (suppressed), 2 (quorum already ESI_2), or 3+ (already ESI_2). -/
theorem heli_changes_only_ab1 (i : Input) (hd : deadZone i = false) (hc : hasCritical i = false)
    (hq : quorum i = false) (h : i.arrival = .helicopter) :
    (direct i).esi = (if abnormal i = 1 then 3 else (direct i).esi) ∧
    (abnormal i = 1 → (direct i).esi = 3) := by
  have key : (direct i).esi = arrivalUpgrade (if quorum i && initialEsi (abnormal i) != 2 then 2 else initialEsi (abnormal i)) i.arrival (abnormal i) := by
    simp [direct, hd, hc]
  have h2 : abnormal i ≠ 2 := fun e => by have := heli_two_abnormal_has_quorum i h e; simp_all
  have hle : abnormal i ≤ 4 := by unfold abnormal; split <;> split <;> split <;> split <;> omega
  constructor
  · split
    · rename_i e; simp [key, hq, h, arrivalUpgrade, initialEsi, e]
    · rfl
  · intro e; simp [key, hq, h, arrivalUpgrade, initialEsi, e]

/-- Critical vital with a dead-zone input: ESI_3, never ESI_1 (concrete witness, also by `decide`). -/
theorem dead_zone_overrides_critical (i : Input) (hc : hasCritical i = true) (hd : deadZone i = true) :
    (direct i).esi = 3 := by
  unfold direct; simp [hd]
