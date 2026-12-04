import SpecKit

/-!
# Marketplace order fulfillment strategy, as rules

Models `determine_fulfillment_strategy` from model.py. Inputs are five enums
(no numeric stock or velocity exists in the code; inventory is a 4-level enum).
Decisions: `method M`, `air`, `downgrade`, `hours H`.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Tier | basic | silver | gold | platinum | enterprise deriving Repr, DecidableEq, Inhabited
inductive Cat | electronics | apparel | food | furniture | books deriving Repr, DecidableEq, Inhabited
inductive Stock | abundant | adequate | limited | critical deriving Repr, DecidableEq, Inhabited
inductive Meth | standard | express | sameDay | pickup | dropShip deriving Repr, DecidableEq, Inhabited
inductive Zone | urban | suburban | rural | international deriving Repr, DecidableEq, Inhabited

def Tier.s : Tier → String | .basic => "Basic" | .silver => "Silver" | .gold => "Gold" | .platinum => "Platinum" | .enterprise => "Enterprise"
def Cat.s : Cat → String | .electronics => "Electronics" | .apparel => "Apparel" | .food => "Food" | .furniture => "Furniture" | .books => "Books"
def Stock.s : Stock → String | .abundant => "Abundant" | .adequate => "Adequate" | .limited => "Limited" | .critical => "Critical"
def Meth.s : Meth → String | .standard => "Standard" | .express => "Express" | .sameDay => "SameDay" | .pickup => "Pickup" | .dropShip => "DropShip"
def Zone.s : Zone → String | .urban => "Urban" | .suburban => "Suburban" | .rural => "Rural" | .international => "International"

def Tier.all : List Tier := [.basic, .silver, .gold, .platinum, .enterprise]
def Cat.all : List Cat := [.electronics, .apparel, .food, .furniture, .books]
def Stock.all : List Stock := [.abundant, .adequate, .limited, .critical]
def Meth.all : List Meth := [.standard, .express, .sameDay, .pickup, .dropShip]
def Zone.all : List Zone := [.urban, .suburban, .rural, .international]

def parseE {α} (all : List α) (s : α → String) (what v : String) : Except String α :=
  match all.find? (fun a => s a == v) with
  | some a => .ok a
  | none => .error s!"bad {what}: {v}"

structure Input where
  tier : Tier
  cat : Cat
  inv : Stock
  meth : Meth
  zone : Zone
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { tier := ← parseE Tier.all Tier.s "tier" (← getStr j "tier"),
         cat := ← parseE Cat.all Cat.s "category" (← getStr j "category"),
         inv := ← parseE Stock.all Stock.s "inventory" (← getStr j "inventory"),
         meth := ← parseE Meth.all Meth.s "method" (← getStr j "method"),
         zone := ← parseE Zone.all Zone.s "zone" (← getStr j "zone") }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("tier", i.tier.s), ("category", i.cat.s), ("inventory", i.inv.s), ("method", i.meth.s), ("zone", i.zone.s)]

def sla : Tier → Int | .basic => 72 | .silver => 48 | .gold => 24 | .platinum => 12 | .enterprise => 6
def mult : Cat → Int | .electronics => 2 | .apparel => 1 | .food => 3 | .furniture => 4 | .books => 1
def zoneH : Zone → Int | .urban => 2 | .suburban => 4 | .rural => 8 | .international => 24
def delivH : Meth → Int | .standard => 72 | .express => 24 | .sameDay => 6 | .pickup => 2 | .dropShip => 96

def zoneSupports : Zone → Meth → Bool
  | .urban, .dropShip => false
  | .urban, _ => true
  | .suburban, .sameDay => false
  | .suburban, .dropShip => false
  | .suburban, _ => true
  | .rural, .standard => true
  | .rural, .dropShip => true
  | .rural, _ => false
  | .international, .standard => true
  | .international, .dropShip => true
  | .international, _ => false

def canAir : Zone → Meth → Bool
  | .urban, .express => true
  | .urban, .sameDay => true
  | .suburban, .express => true
  | .rural, .express => true
  | _, _ => false

def stockOk : Stock → Meth → Bool
  | .critical, m => !(m == .sameDay || m == .express)
  | .limited, m => m != .sameDay
  | _, _ => true

def deadZone (i : Stock) (m : Meth) : Bool := i == .limited && (m == .express || m == .sameDay)

def override (t : Tier) (z : Zone) (c : Cat) (i : Stock) : Bool :=
  (t == .platinum || t == .enterprise) && z == .rural && c != .food && i != .critical

def time (t : Tier) (c : Cat) (z : Zone) (m : Meth) : Int := zoneH z * mult c + delivH m
def slaOk (t : Tier) (c : Cat) (z : Zone) (m : Meth) : Bool := time t c z m ≤ sla t

/-- Facts: every condition the code tests. Hours are given as facts too. -/
def facts (i : Input) : List Fact :=
  let normal := zoneSupports i.zone i.meth && stockOk i.inv i.meth && slaOk i.tier i.cat i.zone i.meth
  when (deadZone i.inv i.meth) (fact "dead_zone") ++
  when (override i.tier i.zone i.cat i.inv && i.meth == .express) (fact "override_express") ++
  when normal (fact "normal_ok") ++
  when (!normal) (fact "normal_fails") ++
  when (zoneSupports i.zone i.meth) (fact "zone_ok") ++
  when (stockOk i.inv i.meth) (fact "stock_ok") ++
  when (slaOk i.tier i.cat i.zone i.meth) (fact "sla_ok") ++
  when (canAir i.zone i.meth) (fact "air_ok") ++
  [fact "requested" [i.meth.s],
   fact "std_hours" [toString (time i.tier i.cat i.zone .standard)],
   fact "expr_hours" [toString (time i.tier i.cat i.zone .express)],
   fact "req_hours" [toString (time i.tier i.cat i.zone i.meth)]]

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "dead zone: Limited + Express/SameDay downgrades to Standard", head := atom "method" [c "Standard"], body := [atom "dead_zone"] },
  { name := "dead zone: Limited + Express/SameDay downgrades to Standard", head := atom "downgrade", body := [atom "dead_zone"] },
  { name := "dead zone: Limited + Express/SameDay downgrades to Standard", head := atom "hours" [v "H"], body := [atom "dead_zone", atom "std_hours" [v "H"]] },
  { name := "premium override: Express from Rural via Air", head := atom "method" [c "Express"], body := [atom "override_express"], neg := [atom "dead_zone"] },
  { name := "premium override: Express from Rural via Air", head := atom "air", body := [atom "override_express"], neg := [atom "dead_zone"] },
  { name := "premium override: Express from Rural via Air", head := atom "hours" [v "H"], body := [atom "override_express", atom "expr_hours" [v "H"]], neg := [atom "dead_zone"] },
  { name := "normal: zone, stock and SLA all satisfied", head := atom "method" [v "M"], body := [atom "normal_ok", atom "requested" [v "M"]], neg := [atom "dead_zone", atom "override_express"] },
  { name := "normal: zone, stock and SLA all satisfied", head := atom "air", body := [atom "normal_ok", atom "air_ok"], neg := [atom "dead_zone", atom "override_express"] },
  { name := "normal: zone, stock and SLA all satisfied", head := atom "hours" [v "H"], body := [atom "normal_ok", atom "req_hours" [v "H"]], neg := [atom "dead_zone", atom "override_express"] },
  { name := "fallback: a criterion failed, Standard", head := atom "method" [c "Standard"], body := [atom "normal_fails"], neg := [atom "dead_zone", atom "override_express"] },
  { name := "fallback: a criterion failed, Standard", head := atom "downgrade", body := [atom "normal_fails"], neg := [atom "dead_zone", atom "override_express"] },
  { name := "fallback: a criterion failed, Standard", head := atom "hours" [v "H"], body := [atom "normal_fails", atom "std_hours" [v "H"]], neg := [atom "dead_zone", atom "override_express"] }
]

def templates : Templates := [("dead_zone", "inventory is Limited and Express/SameDay was requested"),
  ("override_express", "premium seller, Rural, non-Food, non-Critical, Express requested"),
  ("normal_ok", "zone supports the method, stock suffices and SLA is met"),
  ("normal_fails", "zone, stock or SLA fails for the requested method"),
  ("zone_ok", "the zone supports the requested method"), ("stock_ok", "stock suffices for the requested method"),
  ("sla_ok", "the SLA is met by the requested method"), ("air_ok", "air carrier is allowed for zone and method"),
  ("requested", "the requested method"), ("std_hours", "Standard total hours"),
  ("expr_hours", "Express total hours"), ("req_hours", "requested-method total hours"),
  ("method", "the method selected"), ("air", "air carrier can be used"), ("downgrade", "forced downgrade"),
  ("hours", "estimated hours")]

def model : SpecModel := { encode, rules, templates, decisions := ["method", "air", "downgrade", "hours"] }

/-- The same function, written directly. (method, air, hours, downgrade) -/
def direct (i : Input) : Meth × Bool × Int × Bool :=
  if deadZone i.inv i.meth then (.standard, false, time i.tier i.cat i.zone .standard, true)
  else if override i.tier i.zone i.cat i.inv && i.meth == .express then (.express, true, time i.tier i.cat i.zone .express, false)
  else if zoneSupports i.zone i.meth && stockOk i.inv i.meth && slaOk i.tier i.cat i.zone i.meth then
    (i.meth, canAir i.zone i.meth, time i.tier i.cat i.zone i.meth, false)
  else (.standard, false, time i.tier i.cat i.zone .standard, true)

/-! ## Theorems (each ranges over every input: all fields are finite enums, so we case-split and `decide`) -/

/-- Q2: Express is never selected from a Rural warehouse for Food, whatever the tier, stock or request. -/
theorem food_rural_never_express (t : Tier) (s : Stock) (m : Meth) :
    (direct ⟨t, .food, s, m, .rural⟩).1 ≠ .express := by
  cases t <;> cases s <;> cases m <;> decide

/-- Express selected from Rural happens only through the premium override:
    Platinum/Enterprise, non-Food, non-Critical stock, Express requested (and, as Q3 shows, not Limited). -/
theorem rural_express_only_by_override (t : Tier) (c : Cat) (s : Stock) (m : Meth) :
    (direct ⟨t, c, s, m, .rural⟩).1 = .express →
      (t = .platinum ∨ t = .enterprise) ∧ c ≠ .food ∧ s ≠ .critical ∧ m = .express := by
  cases t <;> cases c <;> cases s <;> cases m <;> decide

/-- Q3: with Limited inventory (the code's only "dead zone"), neither Express nor SameDay is ever selected,
    for every tier, category, zone and requested method. -/
theorem dead_zone_never_express_or_sameday (t : Tier) (c : Cat) (m : Meth) (z : Zone) :
    (direct ⟨t, c, .limited, m, z⟩).1 ≠ .express ∧ (direct ⟨t, c, .limited, m, z⟩).1 ≠ .sameDay := by
  cases t <;> cases c <;> cases m <;> cases z <;> decide

/-- Even the premium Rural override is blocked in the dead zone: requested Express, Limited stock,
    Platinum/Enterprise, Rural, non-Food gives a forced Standard downgrade. -/
theorem override_blocked_in_dead_zone (t : Tier) (c : Cat) (h : t = .platinum ∨ t = .enterprise) (hc : c ≠ .food) :
    direct ⟨t, c, .limited, .express, .rural⟩ = (.standard, false, time t c .rural .standard, true) := by
  rcases h with rfl | rfl <;> cases c <;> first | exact absurd rfl hc | decide

/-- Side finding: the SLA test can never pass for Standard (72 h delivery plus processing exceeds every SLA),
    so a requested Standard is always reported as a forced downgrade (to itself). -/
theorem standard_never_meets_sla (t : Tier) (c : Cat) (z : Zone) : slaOk t c z .standard = false := by
  cases t <;> cases c <;> cases z <;> decide

theorem requested_standard_always_downgrade (t : Tier) (c : Cat) (s : Stock) (z : Zone) :
    (direct ⟨t, c, s, .standard, z⟩).2.2.2 = true := by
  cases t <;> cases c <;> cases s <;> cases z <;> decide
