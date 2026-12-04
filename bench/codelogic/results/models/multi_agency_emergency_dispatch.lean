import SpecKit

/-!
# multi_agency_emergency_dispatch as rules

Models `determine_dispatch_decision` from `../model.py`. Branch order in the code:
1. fuel dead zone (fuel 25..35 and distance 15..25): dispatch, backup, escalate
2. critical override (critical incident, distance < 20, not Storm, fuel >= 15): dispatch, backup
3. normal: score = compatible + fuel_ok + time_ok + ready + weather_safe
   score >= 4: dispatch (+ backup for critical/serious fire); score = 3: dispatch, backup, escalate;
   otherwise: no dispatch, escalate.
Response time is checked separately (`responseTime`), not a rule decision.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Cat | rm | sm | cm | rf | sf | cf deriving Repr, Inhabited, DecidableEq
inductive Res | amb | fire | police | heli | hazmat deriving Repr, Inhabited, DecidableEq
inductive Wx | clear | rain | snow | storm deriving Repr, Inhabited, DecidableEq
inductive Tr | light | moderate | heavy | gridlock deriving Repr, Inhabited, DecidableEq

def Cat.parse : String → Except String Cat
  | "RoutineMedical" => .ok .rm | "SeriousMedical" => .ok .sm | "CriticalMedical" => .ok .cm
  | "RoutineFire" => .ok .rf | "SeriousFire" => .ok .sf | "CriticalFire" => .ok .cf
  | s => .error s!"bad category {s}"
def Cat.str : Cat → String
  | .rm => "RoutineMedical" | .sm => "SeriousMedical" | .cm => "CriticalMedical"
  | .rf => "RoutineFire" | .sf => "SeriousFire" | .cf => "CriticalFire"
def Res.parse : String → Except String Res
  | "Ambulance" => .ok .amb | "FireTruck" => .ok .fire | "PoliceUnit" => .ok .police
  | "Helicopter" => .ok .heli | "HazmatTeam" => .ok .hazmat
  | s => .error s!"bad resource {s}"
def Res.str : Res → String
  | .amb => "Ambulance" | .fire => "FireTruck" | .police => "PoliceUnit" | .heli => "Helicopter" | .hazmat => "HazmatTeam"
def Wx.parse : String → Except String Wx
  | "Clear" => .ok .clear | "Rain" => .ok .rain | "Snow" => .ok .snow | "Storm" => .ok .storm
  | s => .error s!"bad weather {s}"
def Wx.str : Wx → String
  | .clear => "Clear" | .rain => "Rain" | .snow => "Snow" | .storm => "Storm"
def Tr.parse : String → Except String Tr
  | "Light" => .ok .light | "Moderate" => .ok .moderate | "Heavy" => .ok .heavy | "Gridlock" => .ok .gridlock
  | s => .error s!"bad traffic {s}"
def Tr.str : Tr → String
  | .light => "Light" | .moderate => "Moderate" | .heavy => "Heavy" | .gridlock => "Gridlock"

structure Input where
  cat : Cat
  distance : Int
  res : Res
  fuel : Int
  ready : Bool
  wx : Wx
  tr : Tr
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { cat := ← Cat.parse (← getStr j "incident_category"), distance := ← getInt j "distance_to_incident",
         res := ← Res.parse (← getStr j "resource_type"), fuel := ← getInt j "fuel_level",
         ready := ← getBool j "resource_ready", wx := ← Wx.parse (← getStr j "weather"),
         tr := ← Tr.parse (← getStr j "traffic") }

def Input.toJson (i : Input) : Json := Json.mkObj [("incident_category", i.cat.str), ("distance_to_incident", i.distance),
  ("resource_type", i.res.str), ("fuel_level", i.fuel), ("resource_ready", i.ready), ("weather", i.wx.str), ("traffic", i.tr.str)]

def priority : Cat → Int
  | .rm => 4 | .sm => 8 | .cm => 16 | .rf => 6 | .sf => 12 | .cf => 24

def compatible : Cat → Res → Bool
  | .rm, .amb | .rm, .police | .rm, .heli => true
  | .sm, .amb | .sm, .heli => true
  | .cm, .amb | .cm, .heli | .cm, .hazmat => true
  | .rf, .fire | .rf, .police => true
  | .sf, .fire | .sf, .hazmat | .sf, .heli => true
  | .cf, .fire | .cf, .hazmat | .cf, .heli => true
  | _, _ => false

def weatherMult : Res → Wx → Int
  | .amb, .clear => 10 | .amb, .rain => 13 | .amb, .snow => 18 | .amb, .storm => 25
  | .fire, .clear => 10 | .fire, .rain => 14 | .fire, .snow => 20 | .fire, .storm => 28
  | .police, .clear => 10 | .police, .rain => 12 | .police, .snow => 16 | .police, .storm => 22
  | .heli, .clear => 10 | .heli, .rain => 18 | .heli, .snow => 40 | .heli, .storm => 100
  | .hazmat, .clear => 15 | .hazmat, .rain => 20 | .hazmat, .snow => 30 | .hazmat, .storm => 45

def trafficMult : Res → Tr → Int
  | .heli, _ => 10
  | .amb, .light => 10 | .amb, .moderate => 15 | .amb, .heavy => 25 | .amb, .gridlock => 50
  | .fire, .light => 10 | .fire, .moderate => 14 | .fire, .heavy => 22 | .fire, .gridlock => 45
  | .police, .light => 10 | .police, .moderate => 12 | .police, .heavy => 18 | .police, .gridlock => 35
  | .hazmat, .light => 10 | .hazmat, .moderate => 18 | .hazmat, .heavy => 30 | .hazmat, .gridlock => 60

def responseTime (i : Input) : Int := (i.distance * weatherMult i.res i.wx * trafficMult i.res i.tr) / 100

def isCritical (c : Cat) : Bool := c == .cm || c == .cf
def minFuel (c : Cat) : Int := if priority c ≥ 20 then 25 else if priority c ≥ 10 then 35 else 50
def backupCat (c : Cat) : Bool := c == .cm || c == .cf || c == .sf

def deadZone (i : Input) : Bool := 25 ≤ i.fuel && i.fuel ≤ 35 && 15 ≤ i.distance && i.distance ≤ 25
def override_ (i : Input) : Bool := isCritical i.cat && i.distance < 20 && i.wx != .storm && i.fuel ≥ 15
def fuelOk (i : Input) : Bool := i.fuel ≥ minFuel i.cat
def timeOk (i : Input) : Bool := responseTime i ≤ 30
def weatherSafe (i : Input) : Bool := !(i.res == .heli && (i.wx == .storm || i.wx == .snow))
def score (i : Input) : Nat :=
  (if compatible i.cat i.res then 1 else 0) + (if fuelOk i then 1 else 0) + (if timeOk i then 1 else 0) +
  (if i.ready then 1 else 0) + (if weatherSafe i then 1 else 0)

def facts (i : Input) : List Fact :=
  when (deadZone i) (fact "dead_zone") ++
  when (override_ i) (fact "override") ++
  when (backupCat i.cat) (fact "backup_category") ++
  when (score i ≥ 4) (fact "score_4_plus") ++
  when (score i == 3) (fact "score_3") ++
  when (score i < 3) (fact "score_low")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "dead zone: dispatch", head := atom "dispatch", body := [atom "dead_zone"] },
  { name := "dead zone: backup", head := atom "backup", body := [atom "dead_zone"] },
  { name := "dead zone: escalate", head := atom "escalate", body := [atom "dead_zone"] },
  { name := "critical override: dispatch", head := atom "dispatch", body := [atom "override"], neg := [atom "dead_zone"] },
  { name := "critical override: backup", head := atom "backup", body := [atom "override"], neg := [atom "dead_zone"] },
  { name := "score >= 4: dispatch", head := atom "dispatch", body := [atom "score_4_plus"], neg := [atom "dead_zone", atom "override"] },
  { name := "score >= 4: backup for critical/serious-fire", head := atom "backup",
    body := [atom "score_4_plus", atom "backup_category"], neg := [atom "dead_zone", atom "override"] },
  { name := "score 3: dispatch", head := atom "dispatch", body := [atom "score_3"], neg := [atom "dead_zone", atom "override"] },
  { name := "score 3: backup", head := atom "backup", body := [atom "score_3"], neg := [atom "dead_zone", atom "override"] },
  { name := "score 3: escalate", head := atom "escalate", body := [atom "score_3"], neg := [atom "dead_zone", atom "override"] },
  { name := "score < 3: no dispatch", head := atom "no_dispatch", body := [atom "score_low"], neg := [atom "dead_zone", atom "override"] },
  { name := "score < 3: escalate", head := atom "escalate", body := [atom "score_low"], neg := [atom "dead_zone", atom "override"] }
]

def templates : Templates := [("dead_zone", "fuel is 25-35% and distance 15-25"),
  ("override", "critical override applies (critical, distance < 20, not Storm, fuel >= 15)"),
  ("backup_category", "incident is critical or serious fire"),
  ("score_4_plus", "at least 4 of 5 criteria hold"), ("score_3", "exactly 3 of 5 criteria hold"),
  ("score_low", "fewer than 3 of 5 criteria hold"),
  ("dispatch", "dispatch approved"), ("no_dispatch", "dispatch refused"),
  ("backup", "backup required"), ("escalate", "escalation needed")]

def model : SpecModel := { encode, rules, templates, decisions := ["dispatch", "no_dispatch", "backup", "escalate"] }

/-- Output of the Python function: (approved, response time, backup, escalation). -/
def direct (i : Input) : Bool × Int × Bool × Bool :=
  if deadZone i then (true, responseTime i, true, true)
  else if override_ i then (true, responseTime i, true, false)
  else if score i ≥ 4 then (true, responseTime i, backupCat i.cat, false)
  else if score i ≥ 3 then (true, responseTime i, true, true)
  else (false, 0, false, true)

/-! ## Theorems -/

/-- Q3: in the dead zone the decision is always dispatch + backup + escalation. -/
theorem dead_zone_always_backup (i : Input) (h : deadZone i = true) : direct i = (true, responseTime i, true, true) := by
  simp [direct, h]

/-- Q3 restated on the raw thresholds (fuel 25..35, distance 15..25). -/
theorem dead_zone_ranges (i : Input) (hf1 : 25 ≤ i.fuel) (hf2 : i.fuel ≤ 35) (hd1 : 15 ≤ i.distance) (hd2 : i.distance ≤ 25) :
    (direct i).2.2.1 = true := by
  have : deadZone i = true := by simp [deadZone, hf1, hf2, hd1, hd2]
  simp [direct, this]

/-- Q2, exact characterisation: a Helicopter in Storm is approved iff in the dead zone,
or at least 3 of the 4 remaining criteria (compatible, fuel ok, time ok, ready) hold. -/
theorem heli_storm_approved_iff (i : Input) (hr : i.res = .heli) (hw : i.wx = .storm) :
    (direct i).1 = true ↔ (deadZone i = true ∨
      ((if compatible i.cat i.res then 1 else 0) + (if fuelOk i then 1 else 0) + (if timeOk i then 1 else 0) +
        (if i.ready then 1 else 0) ≥ 3)) := by
  have hov : override_ i = false := by simp [override_, hw]
  have hws : weatherSafe i = false := by simp [weatherSafe, hr, hw]
  by_cases hd : deadZone i = true
  · simp [direct, hd]
  · simp only [direct, hd, hov, Bool.false_eq_true, ↓reduceIte, score, hws]
    simp
    split <;> split <;> split <;> split <;> simp_all <;> omega

/-- Q2: a Helicopter in Storm is never approved *cleanly* (no escalation) unless... never: with weather unsafe the
score is at most 4, so a clean dispatch needs all four others true, and then it is a normal dispatch. -/
theorem heli_storm_never_override (i : Input) (_hr : i.res = .heli) (hw : i.wx = .storm) : override_ i = false := by
  simp [override_, hw]

/-- Q2: a clean (non-escalated) Helicopter Storm dispatch needs distance <= 3 (response time 10*d <= 30). -/
theorem heli_storm_clean_needs_short (i : Input) (hr : i.res = .heli) (hw : i.wx = .storm)
    (h : (direct i).1 = true ∧ (direct i).2.2.2 = false) : i.distance ≤ 3 := by
  have hov : override_ i = false := by simp [override_, hw]
  have hws : weatherSafe i = false := by simp [weatherSafe, hr, hw]
  have hdz : deadZone i = false := by
    revert h; unfold direct; split <;> simp_all
  have h4 : score i ≥ 4 := by
    refine Classical.byContradiction fun hc => ?_
    have hc' : ¬ score i ≥ 4 := hc
    unfold direct at h
    simp only [hdz, hov, hc', Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> simp_all
  have hs : timeOk i = true := by
    cases hc : timeOk i
    · unfold score at h4
      simp only [hws, hc] at h4
      split at h4 <;> split at h4 <;> split at h4 <;> split at h4 <;> omega
    · rfl
  simp [timeOk, responseTime, hr, hw, weatherMult, trafficMult] at hs
  omega
