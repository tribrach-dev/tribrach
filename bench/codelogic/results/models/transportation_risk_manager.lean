import SpecKit

/-!
# transportation_risk_manager.determine_route_decision as rules

Python order of checks:
1. `_cargo_restrictions`: Air+Hazardous and Sea+Perishable are refused.
2. `_is_route_viable`: Hurricane+WarZone (any mode) and Air+Hurricane+Sanctions are refused.
3. otherwise approved, cost = base * weather_mult * geo_mult, time = base * time_mult,
   emergency = at least 3 of: value > 100000, time_critical < 24, cost < 1000, time < 72.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Mode | truck | rail | air | sea deriving Repr, DecidableEq, Inhabited
inductive Cargo | standard | fragile | hazardous | perishable deriving Repr, DecidableEq, Inhabited
inductive Wx | clear | rain | snow | storm | hurricane deriving Repr, DecidableEq, Inhabited
inductive Geo | stable | tensions | sanctions | warZone deriving Repr, DecidableEq, Inhabited

def Mode.parse : String → Except String Mode
  | "TRUCK" => .ok .truck | "RAIL" => .ok .rail | "AIR" => .ok .air | "SEA" => .ok .sea
  | s => .error s!"bad mode {s}"
def Cargo.parse : String → Except String Cargo
  | "STANDARD" => .ok .standard | "FRAGILE" => .ok .fragile | "HAZARDOUS" => .ok .hazardous
  | "PERISHABLE" => .ok .perishable | s => .error s!"bad cargo {s}"
def Wx.parse : String → Except String Wx
  | "CLEAR" => .ok .clear | "RAIN" => .ok .rain | "SNOW" => .ok .snow | "STORM" => .ok .storm
  | "HURRICANE" => .ok .hurricane | s => .error s!"bad weather {s}"
def Geo.parse : String → Except String Geo
  | "STABLE" => .ok .stable | "TENSIONS" => .ok .tensions | "SANCTIONS" => .ok .sanctions
  | "WAR_ZONE" => .ok .warZone | s => .error s!"bad geo {s}"

def Mode.name : Mode → String | .truck => "TRUCK" | .rail => "RAIL" | .air => "AIR" | .sea => "SEA"
def Cargo.name : Cargo → String | .standard => "STANDARD" | .fragile => "FRAGILE" | .hazardous => "HAZARDOUS" | .perishable => "PERISHABLE"
def Wx.name : Wx → String | .clear => "CLEAR" | .rain => "RAIN" | .snow => "SNOW" | .storm => "STORM" | .hurricane => "HURRICANE"
def Geo.name : Geo → String | .stable => "STABLE" | .tensions => "TENSIONS" | .sanctions => "SANCTIONS" | .warZone => "WAR_ZONE"

structure Input where
  mode : Mode
  cargo : Cargo
  weather : Wx
  geo : Geo
  value : Int
  timeCritical : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { mode := ← Mode.parse (← getStr j "mode"), cargo := ← Cargo.parse (← getStr j "cargo"),
         weather := ← Wx.parse (← getStr j "weather"), geo := ← Geo.parse (← getStr j "geopolitical"),
         value := ← getInt j "cargo_value", timeCritical := ← getInt j "time_critical" }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("mode", i.mode.name), ("cargo", i.cargo.name), ("weather", i.weather.name),
    ("geopolitical", i.geo.name), ("cargo_value", i.value), ("time_critical", i.timeCritical)]

/-! Tables, as in the Python. -/
def baseCost : Mode → Int | .truck => 100 | .rail => 150 | .air => 500 | .sea => 200
def baseTime : Mode → Int | .truck => 48 | .rail => 72 | .air => 8 | .sea => 336

def weatherMult : Mode → Wx → Int
  | .air, .storm => 3 | .air, .hurricane => 5 | .air, .snow => 2 | .air, _ => 1
  | .sea, .hurricane => 4 | .sea, .storm => 2 | .sea, _ => 1
  | .truck, .snow => 3 | .truck, .storm => 2 | .truck, .hurricane => 2 | .truck, _ => 1
  | .rail, .hurricane => 2 | .rail, _ => 1

def geoMult : Mode → Geo → Int
  | .air, .warZone => 4 | .air, .sanctions => 2 | .air, _ => 1
  | .sea, .warZone => 5 | .sea, .sanctions => 3 | .sea, .tensions => 2 | .sea, .stable => 1
  | .truck, .warZone => 3 | .truck, .sanctions => 2 | .truck, _ => 1
  | .rail, .warZone => 3 | .rail, .sanctions => 2 | .rail, _ => 1

def timeMult : Wx → Int | .clear => 1 | .rain => 1 | .snow => 2 | .storm => 2 | .hurricane => 3

def costOf (i : Input) : Int := baseCost i.mode * weatherMult i.mode i.weather * geoMult i.mode i.geo
def timeOf (i : Input) : Int := baseTime i.mode * timeMult i.weather

def cargoBanned (i : Input) : Bool :=
  (i.mode == .air && i.cargo == .hazardous) || (i.mode == .sea && i.cargo == .perishable)
def extremeRisk (i : Input) : Bool := i.weather == .hurricane && i.geo == .warZone
def airGrounded (i : Input) : Bool := i.mode == .air && i.weather == .hurricane && i.geo == .sanctions
def notViable (i : Input) : Bool := extremeRisk i || airGrounded i

def facts (i : Input) : List Fact :=
  when (i.mode == .air && i.cargo == .hazardous) (fact "air_hazardous") ++
  when (i.mode == .sea && i.cargo == .perishable) (fact "sea_perishable") ++
  when (cargoBanned i) (fact "cargo_banned") ++
  when (extremeRisk i) (fact "extreme_risk") ++
  when (airGrounded i) (fact "air_grounded") ++
  when (notViable i) (fact "not_viable") ++
  when (i.value > 100000) (fact "c1_high_value") ++
  when (i.timeCritical < 24) (fact "c2_time_critical") ++
  when (costOf i < 1000) (fact "c3_cheap") ++
  when (timeOf i < 72) (fact "c4_fast")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def emerg (name : String) (body : List String) : Rule :=
  { name := s!"line 'return approved': emergency, {name}", head := atom "emergency_routing",
    body := body.map (atom ·), neg := [atom "cargo_banned", atom "not_viable"] }

def rules : List Rule := [
  { name := "_cargo_restrictions: Air + Hazardous refused", head := atom "rejected_cargo", body := [atom "air_hazardous"] },
  { name := "_cargo_restrictions: Sea + Perishable refused", head := atom "rejected_cargo", body := [atom "sea_perishable"] },
  { name := "_is_route_viable: Hurricane + WarZone refused", head := atom "rejected_route", body := [atom "extreme_risk"],
    neg := [atom "cargo_banned"] },
  { name := "_is_route_viable: Air + Hurricane + Sanctions refused", head := atom "rejected_route", body := [atom "air_grounded"],
    neg := [atom "cargo_banned"] },
  { name := "line 'return approved': cargo ok and route viable", head := atom "approved", body := [],
    neg := [atom "cargo_banned", atom "not_viable"] },
  emerg "value + urgent + cheap" ["c1_high_value", "c2_time_critical", "c3_cheap"],
  emerg "value + urgent + fast" ["c1_high_value", "c2_time_critical", "c4_fast"],
  emerg "value + cheap + fast" ["c1_high_value", "c3_cheap", "c4_fast"],
  emerg "urgent + cheap + fast" ["c2_time_critical", "c3_cheap", "c4_fast"]
]

def templates : Templates := [
  ("air_hazardous", "Air with Hazardous cargo"), ("sea_perishable", "Sea with Perishable cargo"),
  ("cargo_banned", "the cargo is not allowed on this mode"),
  ("extreme_risk", "Hurricane in a WarZone"), ("air_grounded", "Air in a Hurricane under Sanctions"),
  ("not_viable", "the route is not viable"),
  ("c1_high_value", "cargo_value > 100000"), ("c2_time_critical", "time_critical < 24"),
  ("c3_cheap", "adjusted cost < 1000"), ("c4_fast", "adjusted time < 72"),
  ("rejected_cargo", "the route is rejected for the cargo type"),
  ("rejected_route", "the route is rejected as not viable"),
  ("approved", "the route is approved"), ("emergency_routing", "emergency routing is activated")]

def decisionList : List String := ["rejected_cargo", "rejected_route", "approved", "emergency_routing"]

def model : SpecModel := { encode, rules, templates, decisions := decisionList }

/-- The same function, written directly: (approved, cost, time, emergency). -/
def direct (i : Input) : Bool × Int × Int × Bool :=
  if cargoBanned i then (false, 0, 0, false)
  else if notViable i then (false, 0, 0, false)
  else
    let cost := costOf i
    let time := timeOf i
    let n := (if i.value > 100000 then 1 else 0) + (if i.timeCritical < 24 then 1 else 0)
           + (if cost < 1000 then 1 else 0) + (if time < 72 then 1 else 0)
    (true, cost, time, decide (n ≥ 3))

/-! ## Theorems -/

/-- Air + Standard cargo is rejected exactly in a Hurricane under Sanctions or WarZone. -/
theorem air_standard_rejected_iff (i : Input) (hm : i.mode = .air) (hc : i.cargo = .standard) :
    (direct i).1 = false ↔ (i.weather = .hurricane ∧ (i.geo = .sanctions ∨ i.geo = .warZone)) := by
  obtain ⟨mode, cargo, weather, geo, v, t⟩ := i
  simp only at hm hc
  subst hm hc
  cases weather <;> cases geo <;>
    simp [direct, cargoBanned, notViable, extremeRisk, airGrounded]

/-- Air + Standard is rejected only in a hurricane (weather alone cannot reject it otherwise). -/
theorem air_standard_rejected_needs_hurricane (i : Input) (hm : i.mode = .air) (hc : i.cargo = .standard)
    (h : (direct i).1 = false) : i.weather = .hurricane :=
  ((air_standard_rejected_iff i hm hc).1 h).1

/-- Air + Hurricane + Sanctions/WarZone with standard cargo really is rejected (witness). -/
theorem air_standard_rejected_example :
    (direct ⟨.air, .standard, .hurricane, .sanctions, 0, 0⟩).1 = false := by decide

/-- Air, approved, value > 100000 and time_critical < 24: emergency is on iff
    (cost < 1000 or time < 72). -/
theorem air_emergency_iff (i : Input) (hm : i.mode = .air) (hv : i.value > 100000) (ht : i.timeCritical < 24)
    (ha : (direct i).1 = true) :
    (direct i).2.2.2 = true ↔ (costOf i < 1000 ∨ timeOf i < 72) := by
  obtain ⟨mode, cargo, weather, geo, v, t⟩ := i
  simp only at hm hv ht
  subst hm
  cases cargo <;> cases weather <;> cases geo <;>
    simp_all [direct, cargoBanned, notViable, extremeRisk, airGrounded, costOf, timeOf, baseCost, baseTime,
      weatherMult, geoMult, timeMult] <;> omega

/-- Air time is 8 * mult, with mult ≤ 3: 24 < 72, so c4 always holds for approved Air. -/
theorem air_time_always_fast (i : Input) (hm : i.mode = .air) : timeOf i < 72 := by
  obtain ⟨mode, cargo, weather, geo, v, t⟩ := i
  simp only at hm
  subst hm
  cases weather <;> simp [timeOf, baseTime, timeMult]

/-- So for Air, approved, with value > 100000 and time_critical < 24, emergency is ALWAYS on. -/
theorem air_two_conditions_always_emergency (i : Input) (hm : i.mode = .air) (hv : i.value > 100000)
    (ht : i.timeCritical < 24) (ha : (direct i).1 = true) : (direct i).2.2.2 = true :=
  (air_emergency_iff i hm hv ht ha).2 (Or.inr (air_time_always_fast i hm))

/-! ## Sea under geopolitical tension (Q1) -/

/-- For Sea under Tensions/Sanctions/WarZone, the only possible outcomes are the four scenarios:
    rejected for cargo (Perishable), rejected as not viable (Hurricane + WarZone, non-perishable),
    approved, approved with emergency. -/
theorem sea_tension_outcomes (i : Input) (hm : i.mode = .sea) (hg : i.geo ≠ .stable) :
    ((direct i).1 = false ↔ (i.cargo = .perishable ∨ (i.weather = .hurricane ∧ i.geo = .warZone))) := by
  obtain ⟨mode, cargo, weather, geo, v, t⟩ := i
  simp only at hm hg
  subst hm
  cases cargo <;> cases weather <;> cases geo <;>
    simp_all [direct, cargoBanned, notViable, extremeRisk, airGrounded]

/-- Sea emergency routing under tension is only possible with Tensions or Sanctions, never WarZone. -/
theorem sea_war_zone_never_emergency (i : Input) (hm : i.mode = .sea) (hg : i.geo = .warZone) :
    (direct i).2.2.2 = false := by
  obtain ⟨mode, cargo, weather, geo, v, t⟩ := i
  simp only at hm hg
  subst hm hg
  cases cargo <;> cases weather <;>
    simp [direct, cargoBanned, notViable, extremeRisk, airGrounded, costOf, timeOf, baseCost, baseTime, weatherMult,
      geoMult, timeMult] <;> split <;> split <;> simp

/-- Witness: Sea + Tensions + Clear + big urgent cargo does get emergency routing. -/
theorem sea_tensions_emergency_example :
    direct ⟨.sea, .standard, .clear, .tensions, 200000, 10⟩ = (true, 400, 336, true) := by decide
