import SpecKit

/-!
# Emergency shelter assignment (`determine_assignment`) as rules

Python modelled (model.py): dead zone check, priority escalation, capacity,
shelter type, quorum override (2 of: Critical, severe weather, special_req),
then `approved = can_assign and not is_blocked`.

`encode` computes every condition the code tests as a given fact. Each
returned field is a decision. Rules are named after the branch.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Priority | critical | high | medium | low
  deriving Repr, DecidableEq, Inhabited
inductive Medical | noMedical | minor | chronic | acute | disabled
  deriving Repr, DecidableEq, Inhabited
inductive Weather | clear | rain | storm | extreme
  deriving Repr, DecidableEq, Inhabited
inductive Capacity | full | nearFull | available | ample
  deriving Repr, DecidableEq, Inhabited
inductive Shelter | standard | medical | weatherProtected
  deriving Repr, DecidableEq, Inhabited

def Priority.parse : String → Except String Priority
  | "Critical" => .ok .critical | "High" => .ok .high | "Medium" => .ok .medium | "Low" => .ok .low
  | s => .error s!"bad priority {s}"
def Medical.parse : String → Except String Medical
  | "NoMedical" => .ok .noMedical | "Minor" => .ok .minor | "Chronic" => .ok .chronic
  | "Acute" => .ok .acute | "Disabled" => .ok .disabled
  | s => .error s!"bad medical {s}"
def Weather.parse : String → Except String Weather
  | "Clear" => .ok .clear | "Rain" => .ok .rain | "Storm" => .ok .storm | "Extreme" => .ok .extreme
  | s => .error s!"bad weather {s}"
def Capacity.parse : String → Except String Capacity
  | "Full" => .ok .full | "NearFull" => .ok .nearFull | "Available" => .ok .available | "Ample" => .ok .ample
  | s => .error s!"bad capacity {s}"

def Priority.name : Priority → String
  | .critical => "Critical" | .high => "High" | .medium => "Medium" | .low => "Low"
def Medical.name : Medical → String
  | .noMedical => "NoMedical" | .minor => "Minor" | .chronic => "Chronic" | .acute => "Acute" | .disabled => "Disabled"
def Weather.name : Weather → String
  | .clear => "Clear" | .rain => "Rain" | .storm => "Storm" | .extreme => "Extreme"
def Capacity.name : Capacity → String
  | .full => "Full" | .nearFull => "NearFull" | .available => "Available" | .ample => "Ample"

structure Input where
  priority : Priority
  medical : Medical
  weather : Weather
  capacity : Capacity
  special : Bool
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { priority := ← Priority.parse (← getStr j "priority"),
         medical := ← Medical.parse (← getStr j "medical"),
         weather := ← Weather.parse (← getStr j "weather"),
         capacity := ← Capacity.parse (← getStr j "capacity"),
         special := ← getBool j "special_req" }

def Input.toJson (i : Input) : Json := Json.mkObj
  [("priority", i.priority.name), ("medical", i.medical.name), ("weather", i.weather.name),
   ("capacity", i.capacity.name), ("special_req", i.special)]

/-! Helper predicates, as in the Python. -/
def deadZone (i : Input) : Bool :=
  i.capacity == .nearFull && i.priority == .high && i.medical == .minor
def hasCap (i : Input) : Bool := i.capacity == .available || i.capacity == .ample
def needsMedShelter (i : Input) : Bool :=
  i.medical == .chronic || i.medical == .acute || i.medical == .disabled
def needsWeatherProt (i : Input) : Bool :=
  i.weather == .extreme || (i.weather == .storm && (i.medical == .acute || i.medical == .disabled))
def severe (i : Input) : Bool := i.weather == .extreme || i.weather == .storm
/-- Escalation (Medium->High, Low->Medium at NearFull). It never yields Critical,
so the quorum's "Critical" condition is just the original priority. -/
def escalates (i : Input) : Bool :=
  i.capacity == .nearFull && (i.priority == .medium || i.priority == .low)

def facts (i : Input) : List Fact :=
  when (deadZone i) (fact "dead_zone") ++
  when (i.priority == .critical) (fact "critical") ++
  when (severe i) (fact "severe_weather") ++
  when i.special (fact "special_req") ++
  when (hasCap i) (fact "has_capacity") ++
  when (needsMedShelter i) (fact "needs_medical_shelter") ++
  when (needsWeatherProt i) (fact "needs_weather_protection") ++
  when (escalates i) (fact "escalates") ++
  when (i.weather == .extreme) (fact "extreme_weather") ++
  when (i.capacity == .full) (fact "full")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  -- dead zone (line: is_in_dead_zone) returns first
  { name := "dead zone: NearFull + High + Minor is rejected and invalid", head := atom "rejected", body := [atom "dead_zone"] },
  { name := "dead zone: NearFull + High + Minor is rejected and invalid", head := atom "invalid", body := [atom "dead_zone"] },
  { name := "dead zone: shelter defaults to Standard", head := atom "shelter_standard", body := [atom "dead_zone"] },
  -- quorum: 2 of {Critical, severe weather, special_req}
  { name := "quorum: Critical + severe weather", head := atom "override", body := [atom "critical", atom "severe_weather"], neg := [atom "dead_zone"] },
  { name := "quorum: Critical + special requirement", head := atom "override", body := [atom "critical", atom "special_req"], neg := [atom "dead_zone"] },
  { name := "quorum: severe weather + special requirement", head := atom "override", body := [atom "severe_weather", atom "special_req"], neg := [atom "dead_zone"] },
  -- escalation
  { name := "escalation: NearFull raises Medium/Low", head := atom "escalated", body := [atom "escalates"], neg := [atom "dead_zone"] },
  -- shelter type
  { name := "shelter: medical condition needs Medical", head := atom "shelter_medical", body := [atom "needs_medical_shelter"], neg := [atom "dead_zone"] },
  { name := "shelter: weather protection needed", head := atom "shelter_weather", body := [atom "needs_weather_protection"],
    neg := [atom "dead_zone", atom "needs_medical_shelter"] },
  { name := "shelter: otherwise Standard", head := atom "shelter_standard", body := [],
    neg := [atom "dead_zone", atom "needs_medical_shelter", atom "needs_weather_protection"] },
  -- approval
  { name := "approval: emergency override bypasses capacity", head := atom "approved", body := [atom "override"] },
  { name := "approval: shelter has capacity", head := atom "approved", body := [atom "has_capacity"], neg := [atom "dead_zone"] },
  -- rejection: no capacity and fewer than 2 quorum conditions
  { name := "rejection: no capacity, no quorum condition", head := atom "rejected", body := [],
    neg := [atom "dead_zone", atom "has_capacity", atom "critical", atom "severe_weather", atom "special_req"] },
  { name := "rejection: no capacity, only Critical", head := atom "rejected", body := [atom "critical"],
    neg := [atom "dead_zone", atom "has_capacity", atom "severe_weather", atom "special_req"] },
  { name := "rejection: no capacity, only severe weather", head := atom "rejected", body := [atom "severe_weather"],
    neg := [atom "dead_zone", atom "has_capacity", atom "critical", atom "special_req"] },
  { name := "rejection: no capacity, only special requirement", head := atom "rejected", body := [atom "special_req"],
    neg := [atom "dead_zone", atom "has_capacity", atom "critical", atom "severe_weather"] }
]

def templates : Templates := [
  ("dead_zone", "capacity is NearFull, priority High and medical Minor"),
  ("critical", "priority is Critical"),
  ("severe_weather", "weather is Storm or Extreme"),
  ("special_req", "a special requirement is flagged"),
  ("has_capacity", "capacity is Available or Ample"),
  ("needs_medical_shelter", "medical condition is Chronic, Acute or Disabled"),
  ("needs_weather_protection", "weather is Extreme, or Storm with Acute/Disabled"),
  ("escalates", "capacity is NearFull and priority Medium or Low"),
  ("extreme_weather", "weather is Extreme"),
  ("full", "capacity is Full"),
  ("override", "the emergency override quorum (2 of 3) holds"),
  ("escalated", "priority is escalated"),
  ("approved", "the assignment is approved"),
  ("rejected", "the assignment is rejected"),
  ("invalid", "the decision is flagged invalid (dead zone)"),
  ("shelter_standard", "a Standard shelter is assigned"),
  ("shelter_medical", "a Medical shelter is assigned"),
  ("shelter_weather", "a WeatherProtected shelter is assigned")]

def decisionNames : List String := ["approved", "rejected", "invalid", "override", "escalated",
                "shelter_standard", "shelter_medical", "shelter_weather"]

def model : SpecModel := { encode, rules, templates, decisions := decisionNames }

/-- The same function, written directly (mirrors the Python line by line). -/
structure Out where
  approved : Bool
  shelter : Shelter
  ovr : Bool
  escalated : Bool
  valid : Bool
deriving Repr, DecidableEq

def direct (i : Input) : Out :=
  if deadZone i then ⟨false, .standard, false, false, false⟩
  else
    let shelter :=
      if needsMedShelter i then Shelter.medical
      else if needsWeatherProt i then Shelter.weatherProtected
      else Shelter.standard
    -- check_emergency_override(escalated_priority, weather_severe, special_req)
    let c := [i.priority == .critical, severe i, i.special].filter id |>.length
    let ov := decide (c ≥ 2)
    let canAssign := ov || hasCap i
    let blocked := i.capacity == .full && !ov && !(i.weather == .extreme)
    ⟨canAssign && !blocked, shelter, ov, escalates i, true⟩

/-! ## Theorems (all inputs; the domain is finite so each is a case split) -/

/-- Approval outside the dead zone is exactly `override or has capacity`:
the "blocked" clause (Full and no override, except Extreme) never changes
the result, because Full already implies no capacity. -/
theorem approved_iff (i : Input) (h : deadZone i = false) :
    (direct i).approved = (decide ((([i.priority == .critical, severe i, i.special].filter id).length ≥ 2)) || hasCap i) := by
  obtain ⟨p, m, w, c, s⟩ := i
  cases p <;> cases m <;> cases w <;> cases c <;> cases s <;> simp_all (config := {decide := true}) [direct, deadZone, hasCap, severe]

/-- Q3: Extreme weather with Critical priority is always approved (any medical
condition, capacity, special flag). -/
theorem extreme_critical_approved (i : Input) (hp : i.priority = .critical) (hw : i.weather = .extreme) :
    (direct i).approved = true := by
  obtain ⟨p, m, w, c, s⟩ := i
  simp only at hp hw
  subst hp hw
  cases m <;> cases c <;> cases s <;> simp (config := {decide := true}) [direct, deadZone, hasCap, severe]

/-- Q2: Critical priority with a medical need CAN be rejected: witness. -/
theorem critical_medical_can_be_rejected :
    (direct ⟨.critical, .acute, .clear, .full, false⟩).approved = false := by decide

/-- Q2, exact: a Critical evacuee is rejected exactly when capacity is Full or
NearFull, the weather is Clear or Rain, and there is no special requirement
(independent of the medical condition). -/
theorem critical_rejected_iff (i : Input) (hp : i.priority = .critical) :
    (direct i).approved = false ↔
      ((i.capacity = .full ∨ i.capacity = .nearFull) ∧ (i.weather = .clear ∨ i.weather = .rain) ∧ i.special = false) := by
  obtain ⟨p, m, w, c, s⟩ := i
  simp only at hp
  subst hp
  cases m <;> cases w <;> cases c <;> cases s <;> simp (config := {decide := true}) [direct, deadZone, hasCap, severe]

/-- Critical + medical need is never rejected as invalid (the dead zone needs High). -/
theorem critical_never_invalid (i : Input) (hp : i.priority = .critical) : (direct i).valid = true := by
  obtain ⟨p, m, w, c, s⟩ := i
  simp only at hp
  subst hp
  cases m <;> cases w <;> cases c <;> cases s <;> simp (config := {decide := true}) [direct, deadZone]

/-- The code's comment says Extreme weather always allows assignment in a Full
shelter. It does not: a non-Critical evacuee with no special requirement is
rejected in a Full shelter under Extreme weather. -/
theorem extreme_full_can_be_rejected :
    (direct ⟨.low, .noMedical, .extreme, .full, false⟩).approved = false := by decide

/-- ...and the `is_blocked` clause is dead code: approval never depends on it. -/
theorem blocked_clause_is_redundant (i : Input) :
    (direct i).approved = (!deadZone i && ((direct i).ovr || hasCap i)) := by
  obtain ⟨p, m, w, c, s⟩ := i
  cases p <;> cases m <;> cases w <;> cases c <;> cases s <;> simp (config := {decide := true}) [direct, deadZone, hasCap, severe]
