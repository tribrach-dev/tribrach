import SpecKit

/-!
# deep_space_nav_planning_system: determine_trajectory as rules

Models `model.py` (one level up). Distances and velocities are integers here;
every threshold in the code is an integer, so strict/non-strict boundaries are
the same as for floats except for values strictly between two integers, which
fall on the same side as the integer below (checked in the Python comparison).
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Nav | cruise | approach | emergency deriving Repr, DecidableEq, Inhabited
inductive Fuel | abundant | moderate | low | critical deriving Repr, DecidableEq, Inhabited

structure Input where
  nav : Nav
  dist : Int
  vel : Int
  fuel : Fuel
  clear : Bool
deriving Repr, Inhabited

def Nav.ofStr : String → Except String Nav
  | "Cruise" => pure .cruise | "Approach" => pure .approach | "Emergency" => pure .emergency
  | s => throw s!"bad nav_state {s}"
def Nav.str : Nav → String | .cruise => "Cruise" | .approach => "Approach" | .emergency => "Emergency"
def Fuel.ofStr : String → Except String Fuel
  | "Abundant" => pure .abundant | "Moderate" => pure .moderate | "Low" => pure .low | "Critical" => pure .critical
  | s => throw s!"bad fuel_level {s}"
def Fuel.str : Fuel → String
  | .abundant => "Abundant" | .moderate => "Moderate" | .low => "Low" | .critical => "Critical"

def Input.ofJson (j : Json) : Except String Input := do
  pure { nav := ← Nav.ofStr (← getStr j "nav_state"), dist := ← getInt j "distance_to_target",
         vel := ← getInt j "velocity", fuel := ← Fuel.ofStr (← getStr j "fuel_level"),
         clear := ← getBool j "trajectory_clear" }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("nav_state", i.nav.str), ("distance_to_target", i.dist), ("velocity", i.vel),
              ("fuel_level", i.fuel.str), ("trajectory_clear", i.clear)]

def deadZone (i : Input) : Bool := 9800 ≤ i.dist && i.dist ≤ 10200 && 48 ≤ i.vel && i.vel ≤ 52
def isClose (i : Input) : Bool := i.dist < 5000
def veryClose (i : Input) : Bool := i.dist < 1000
def isFast (i : Input) : Bool := i.vel > 50
def distSafe (i : Input) : Bool := i.dist > 500
def velSafe (i : Input) : Bool := i.vel < 100
def fuelOk (i : Input) : Bool := i.fuel != .critical
def quorum (i : Input) : Bool :=
  (distSafe i).toNat + (velSafe i).toNat + (fuelOk i).toNat + i.clear.toNat ≥ 3

def facts (i : Input) : List Fact :=
  when (deadZone i) (fact "dead_zone") ++
  when (i.nav == .emergency) (fact "emergency") ++
  when (isClose i) (fact "close") ++
  when (veryClose i && isFast i) (fact "very_close_fast") ++
  when (quorum i) (fact "quorum") ++
  when (!quorum i) (fact "no_quorum") ++
  when (i.fuel == .abundant) (fact "fuel_abundant") ++
  when (i.fuel == .moderate) (fact "fuel_moderate") ++
  when (i.fuel == .low) (fact "fuel_low") ++
  when (i.fuel == .critical) (fact "fuel_critical")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def pre : List Atom := [atom "dead_zone", atom "emergency", atom "very_close_fast"]

def rules : List Rule := [
  -- dead zone
  { name := "dead zone check: coast, off, unsafe", head := atom "coast", body := [atom "dead_zone"] },
  { name := "dead zone check: coast, off, unsafe", head := atom "off", body := [atom "dead_zone"] },
  { name := "dead zone check: coast, off, unsafe", head := atom "unsafe", body := [atom "dead_zone"] },
  -- emergency
  { name := "emergency state: coast, off, unsafe", head := atom "coast", body := [atom "emergency"], neg := [atom "dead_zone"] },
  { name := "emergency state: coast, off, unsafe", head := atom "off", body := [atom "emergency"], neg := [atom "dead_zone"] },
  { name := "emergency state: coast, off, unsafe", head := atom "unsafe", body := [atom "emergency"], neg := [atom "dead_zone"] },
  -- aerobrake
  { name := "very close and fast: aerobrake, RCS, unsafe", head := atom "aerobrake", body := [atom "very_close_fast"], neg := [atom "dead_zone", atom "emergency"] },
  { name := "very close and fast: aerobrake, RCS, unsafe", head := atom "rcs", body := [atom "very_close_fast"], neg := [atom "dead_zone", atom "emergency"] },
  { name := "very close and fast: aerobrake, RCS, unsafe", head := atom "unsafe", body := [atom "very_close_fast"], neg := [atom "dead_zone", atom "emergency"] },
  -- quorum and close: burn with fuel-dependent propulsion
  { name := "quorum, close: burn, safe", head := atom "burn", body := [atom "quorum", atom "close"], neg := pre },
  { name := "quorum, close: burn, safe", head := atom "safe", body := [atom "quorum", atom "close"], neg := pre },
  { name := "quorum, close, Abundant: chemical", head := atom "chemical", body := [atom "quorum", atom "close", atom "fuel_abundant"], neg := pre },
  { name := "quorum, close, Moderate: ion", head := atom "ion", body := [atom "quorum", atom "close", atom "fuel_moderate"], neg := pre },
  { name := "quorum, close, Low: RCS", head := atom "rcs", body := [atom "quorum", atom "close", atom "fuel_low"], neg := pre },
  { name := "quorum, close, Critical: off", head := atom "off", body := [atom "quorum", atom "close", atom "fuel_critical"], neg := pre },
  -- quorum and not close: coast on ion
  { name := "quorum, not close: coast, ion, safe", head := atom "coast", body := [atom "quorum"], neg := pre ++ [atom "close"] },
  { name := "quorum, not close: coast, ion, safe", head := atom "ion", body := [atom "quorum"], neg := pre ++ [atom "close"] },
  { name := "quorum, not close: coast, ion, safe", head := atom "safe", body := [atom "quorum"], neg := pre ++ [atom "close"] },
  -- no quorum
  { name := "no quorum: coast, off, unsafe", head := atom "coast", body := [atom "no_quorum"], neg := pre },
  { name := "no quorum: coast, off, unsafe", head := atom "off", body := [atom "no_quorum"], neg := pre },
  { name := "no quorum: coast, off, unsafe", head := atom "unsafe", body := [atom "no_quorum"], neg := pre }
]

def templates : Templates := [("dead_zone", "distance is 9800-10200 and velocity 48-52"),
  ("emergency", "nav state is Emergency"), ("close", "distance is under 5000"),
  ("very_close_fast", "distance is under 1000 and velocity over 50"),
  ("quorum", "at least 3 of 4 safety conditions hold"), ("no_quorum", "fewer than 3 of 4 safety conditions hold"),
  ("fuel_abundant", "fuel is Abundant"), ("fuel_moderate", "fuel is Moderate"), ("fuel_low", "fuel is Low"),
  ("fuel_critical", "fuel is Critical"),
  ("burn", "maneuver is Burn"), ("coast", "maneuver is Coast"), ("aerobrake", "maneuver is Aerobrake"),
  ("chemical", "propulsion is Chemical"), ("ion", "propulsion is Ion"), ("rcs", "propulsion is RCS"),
  ("off", "propulsion is Off"), ("safe", "safe is true"), ("unsafe", "safe is false")]

def model : SpecModel where
  encode := encode
  rules := rules
  templates := templates
  decisions := ["burn", "coast", "aerobrake", "chemical", "ion", "rcs", "off", "safe", "unsafe"]

inductive Man | burn | coast | aerobrake deriving Repr, DecidableEq
inductive Prop' | chemical | ion | rcs | off deriving Repr, DecidableEq

def fuelProp : Fuel → Prop'
  | .abundant => .chemical | .moderate => .ion | .low => .rcs | .critical => .off

/-- The same function, written directly. -/
def direct (i : Input) : Man × Prop' × Bool :=
  if deadZone i then (.coast, .off, false)
  else if i.nav == .emergency then (.coast, .off, false)
  else if veryClose i && isFast i then (.aerobrake, .rcs, false)
  else if quorum i then
    (if isClose i then (.burn, fuelProp i.fuel, true) else (.coast, .ion, true))
  else (.coast, .off, false)

/-- Aerobrake happens exactly when: not dead zone, not emergency, dist < 1000, vel > 50. -/
theorem aerobrake_iff (i : Input) :
    (direct i).1 = .aerobrake ↔
      (deadZone i = false ∧ i.nav ≠ .emergency ∧ i.dist < 1000 ∧ i.vel > 50) := by
  by_cases h1 : deadZone i = true <;> by_cases h2 : i.nav = .emergency <;>
  by_cases h3 : (i.dist < 1000 ∧ i.vel > 50) <;> by_cases h4 : quorum i = true <;>
  by_cases h5 : isClose i = true <;>
  simp_all [direct, veryClose, isFast] <;> split <;> simp_all <;> omega

/-- Aerobrake is possible with Abundant fuel. -/
theorem aerobrake_with_abundant :
    ∃ i : Input, i.fuel = .abundant ∧ (direct i).1 = .aerobrake :=
  ⟨⟨.cruise, 500, 60, .abundant, true⟩, rfl, by decide⟩

/-- Aerobrake is independent of the fuel level. -/
theorem aerobrake_fuel_independent (i : Input) (f : Fuel) :
    (direct i).1 = .aerobrake → (direct { i with fuel := f }).1 = .aerobrake := by
  rw [aerobrake_iff, aerobrake_iff]
  intro ⟨a, b, c, d⟩
  refine ⟨?_, b, c, d⟩
  simpa [deadZone] using a

/-- Emergency always gives propulsion Off (and Coast, unsafe). -/
theorem emergency_off (i : Input) : i.nav = .emergency → (direct i).2.1 = .off := by
  intro h
  unfold direct
  simp [h]
