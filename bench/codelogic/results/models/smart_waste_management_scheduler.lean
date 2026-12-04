import SpecKit

/-!
# smart_waste_management_scheduler: determine_collection_decision

Model of `model.py`. Decisions: `approved`, `rejected`, `special_handling`.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Waste | recyclable | organic | general | hazardous
deriving Repr, DecidableEq, Inhabited

inductive Weather | sunny | rainy | snowy | extreme
deriving Repr, DecidableEq, Inhabited

inductive Truck | standard | organicOnly | hazardousOnly | multiType
deriving Repr, DecidableEq, Inhabited

def Waste.str : Waste → String
  | .recyclable => "recyclable" | .organic => "organic" | .general => "general" | .hazardous => "hazardous"
def Weather.str : Weather → String
  | .sunny => "sunny" | .rainy => "rainy" | .snowy => "snowy" | .extreme => "extreme"
def Truck.str : Truck → String
  | .standard => "standard" | .organicOnly => "organic_only" | .hazardousOnly => "hazardous_only"
  | .multiType => "multi_type"

def Waste.parse : String → Except String Waste
  | "recyclable" => pure .recyclable | "organic" => pure .organic | "general" => pure .general
  | "hazardous" => pure .hazardous | s => throw s!"bad waste {s}"
def Weather.parse : String → Except String Weather
  | "sunny" => pure .sunny | "rainy" => pure .rainy | "snowy" => pure .snowy
  | "extreme" => pure .extreme | s => throw s!"bad weather {s}"
def Truck.parse : String → Except String Truck
  | "standard" => pure .standard | "organic_only" => pure .organicOnly
  | "hazardous_only" => pure .hazardousOnly | "multi_type" => pure .multiType
  | s => throw s!"bad truck {s}"

structure Input where
  fill : Int
  waste : Waste
  days : Int
  truck : Truck
  weather : Weather
  fuel : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { fill := ← getInt j "fill_pct", waste := ← Waste.parse (← getStr j "waste"),
         days := ← getInt j "days_since_empty", truck := ← Truck.parse (← getStr j "truck_cap"),
         weather := ← Weather.parse (← getStr j "weather"), fuel := ← getInt j "fuel_level" }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("fill_pct", i.fill), ("waste", i.waste.str), ("days_since_empty", i.days),
    ("truck_cap", i.truck.str), ("weather", i.weather.str), ("fuel_level", i.fuel)]

def threshold : Waste → Int
  | .hazardous => 75 | .organic => 80 | .recyclable => 85 | .general => 90
def urgency : Waste → Int
  | .hazardous => 50 | .organic => 30 | .recyclable => 10 | .general => 20
def mult : Weather → Int
  | .sunny => 1 | .rainy => 2 | .snowy => 3 | .extreme => 5

def canCollect : Truck → Waste → Bool
  | .hazardousOnly, w => w == .hazardous
  | .organicOnly, w => w == .organic
  | .multiType, _ => true
  | .standard, w => !(w == .hazardous || w == .organic)

def emergency (i : Input) : Bool := i.waste == .hazardous && i.fill ≥ 90

def finalPriority (i : Input) : Int :=
  let base := i.fill + i.days * 5 + urgency i.waste
  let esc := if i.fill ≥ threshold i.waste then base * 2 else base
  if i.weather == .extreme then esc / 2 else esc

structure Out where
  approved : Bool
  priority : Int
  special : Bool
  time : Int
deriving Repr, DecidableEq

/-- The Python, written directly. -/
def direct (i : Input) : Out :=
  if !canCollect i.truck i.waste then ⟨false, 0, false, 0⟩
  else if emergency i then ⟨true, 1000, true, 30 * mult i.weather⟩
  else if !(i.fuel ≥ 20) then ⟨false, 0, false, 0⟩
  else
    let p := finalPriority i
    let a := decide (p ≥ 50)
    ⟨a, p, i.waste == .hazardous, (if a then 45 else 0) * mult i.weather⟩

def facts (i : Input) : List Fact :=
  [fact s!"waste_{i.waste.str}", fact s!"truck_{i.truck.str}", fact s!"weather_{i.weather.str}"] ++
  when (!canCollect i.truck i.waste) (fact "incompatible") ++
  when (emergency i) (fact "emergency") ++
  when (i.fuel < 20) (fact "low_fuel") ++
  when (finalPriority i ≥ 50) (fact "priority_ok")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 'if not can_collect': truck cannot take this waste", head := atom "rejected", body := [atom "incompatible"] },
  { name := "line 'if is_emergency': hazardous at 90%+ approved", head := atom "approved", body := [atom "emergency"],
    neg := [atom "incompatible"] },
  { name := "line 'if is_emergency': hazardous at 90%+ needs special handling", head := atom "special_handling",
    body := [atom "emergency"], neg := [atom "incompatible"] },
  { name := "line 'if not sufficient_fuel': fuel below 20 rejects", head := atom "rejected", body := [atom "low_fuel"],
    neg := [atom "incompatible", atom "emergency"] },
  { name := "line 'approved = final_priority >= 50': priority high enough", head := atom "approved",
    body := [atom "priority_ok"], neg := [atom "incompatible", atom "emergency", atom "low_fuel"] },
  { name := "line 'approved = final_priority >= 50': priority too low", head := atom "rejected", body := [],
    neg := [atom "incompatible", atom "emergency", atom "low_fuel", atom "priority_ok"] },
  { name := "line 'requires_special_handling=(waste == HAZARDOUS)'", head := atom "special_handling",
    body := [atom "waste_hazardous"], neg := [atom "incompatible", atom "emergency", atom "low_fuel"] }
]

def templates : Templates := [("incompatible", "the truck cannot collect this waste type"),
  ("emergency", "hazardous waste is at 90% or more"), ("low_fuel", "fuel is below 20"),
  ("priority_ok", "the final priority is at least 50"), ("waste_hazardous", "the waste is hazardous"),
  ("waste_organic", "the waste is organic"), ("waste_general", "the waste is general"),
  ("waste_recyclable", "the waste is recyclable"), ("truck_standard", "the truck is standard"),
  ("truck_organic_only", "the truck is organic-only"), ("truck_hazardous_only", "the truck is hazardous-only"),
  ("truck_multi_type", "the truck is multi-type"), ("weather_sunny", "weather is sunny"),
  ("weather_rainy", "weather is rainy"), ("weather_snowy", "weather is snowy"), ("weather_extreme", "weather is extreme"),
  ("approved", "collection is approved"), ("rejected", "collection is not approved"),
  ("special_handling", "special handling is required")]

def model : SpecModel := { encode, rules, templates, decisions := ["approved", "rejected", "special_handling"] }

/-! ## Theorems -/

/-- Q2: approval with fuel < 20 happens only for the hazardous emergency. -/
theorem low_fuel_approved_iff (i : Input) (h : i.fuel < 20) :
    (direct i).approved = true ↔ (canCollect i.truck i.waste = true ∧ emergency i = true) := by
  unfold direct
  by_cases h1 : canCollect i.truck i.waste = true <;> by_cases h2 : emergency i = true <;>
    simp_all <;> omega

/-- And the emergency itself needs no fuel: it is approved for any fuel level. -/
theorem emergency_any_fuel (i : Input) (hc : canCollect i.truck i.waste = true) (he : emergency i = true) :
    (direct i).approved = true := by
  unfold direct; simp [hc, he]

/-- Q3: organic at exactly 80%, sunny, fuel >= 20, compatible truck: priority is always >= 50 provided days >= 0
(fails only for absurd negative days). -/
theorem organic_80_sunny_approved (i : Input) (hw : i.waste = .organic) (hf : i.fill = 80)
    (hs : i.weather = .sunny) (hfu : i.fuel ≥ 20) (hd : i.days ≥ 0) (hc : canCollect i.truck i.waste = true) :
    (direct i).approved = true := by
  have he : emergency i = false := by simp [emergency, hw]
  rw [hw] at hc
  simp [direct, hc, he, finalPriority, threshold, urgency, hfu, hw, hf, hs]
  omega

/-- Q3 (truck matters): standard truck cannot take organic, hazardous-only cannot either. -/
theorem organic_incompatible (i : Input) (hw : i.waste = .organic) (ht : i.truck = .standard ∨ i.truck = .hazardousOnly) :
    (direct i).approved = false := by
  rcases ht with ht | ht <;> simp [direct, canCollect, hw, ht]
