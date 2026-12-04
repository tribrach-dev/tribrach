import SpecKit

/-!
# distributed_virtual_power_controller: `determine_dispatch` as rules

Frequency is an `Int` in millihertz (59 Hz = 59000), so the thresholds
`< 59` and `> 61` are exact integer comparisons.
`congestion` threshold: `(25 * 13) // 10 = 32`; `emergency` (50) is never
reached because the emergency branch returns first.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Res | solar | battery | ev | load deriving DecidableEq, Repr, Inhabited
inductive Grid | normal | congestion | emergency deriving DecidableEq, Repr, Inhabited

structure Input where
  res : Res
  grid : Grid
  soc : Int
  price : Int
  solar : Int
  freq : Int  -- millihertz
deriving Repr, Inhabited

def Res.name : Res → String | .solar => "solar" | .battery => "battery" | .ev => "ev_charger" | .load => "load"
def Grid.name : Grid → String | .normal => "normal" | .congestion => "congestion" | .emergency => "emergency"

def Input.ofJson (j : Json) : Except String Input := do
  let r ← getStr j "resource_type"
  let g ← getStr j "grid_condition"
  let res ← match r with
    | "solar" => pure Res.solar | "battery" => pure Res.battery
    | "ev_charger" => pure Res.ev | "load" => pure Res.load
    | _ => throw s!"bad resource_type {r}"
  let grid ← match g with
    | "normal" => pure Grid.normal | "congestion" => pure Grid.congestion
    | "emergency" => pure Grid.emergency
    | _ => throw s!"bad grid_condition {g}"
  pure { res, grid, soc := ← getInt j "battery_soc", price := ← getInt j "electricity_price",
         solar := ← getInt j "solar_generation", freq := ← getInt j "grid_frequency_mhz" }

def Input.toJson (i : Input) : Json := Json.mkObj [("resource_type", i.res.name), ("grid_condition", i.grid.name),
  ("battery_soc", i.soc), ("electricity_price", i.price), ("solar_generation", i.solar),
  ("grid_frequency_mhz", i.freq)]

/-! ## Conditions, shared by `facts` and `direct` -/

def deadZone (i : Input) : Bool := (48 ≤ i.soc && i.soc ≤ 52) && (18 ≤ i.price && i.price ≤ 22)
def threshold (g : Grid) : Int := match g with | .normal => 25 | .congestion => 32 | .emergency => 50
def highPrice (i : Input) : Bool := i.price ≥ threshold i.grid
def lowPrice (i : Input) : Bool := i.price < 15
def priceFav (i : Input) : Bool := highPrice i && i.soc > 20
def socAdequate (i : Input) : Bool := 30 ≤ i.soc && i.soc ≤ 90
def gridNeeds (i : Input) : Bool := i.freq < 59000 || i.freq > 61000
def quorum (i : Input) : Bool := (priceFav i).toNat + (socAdequate i).toNat + (gridNeeds i).toNat ≥ 2
def dischCond (i : Input) : Bool := highPrice i && i.soc > 40
def chargeCond (i : Input) : Bool := lowPrice i && i.soc < 80
def loadCond (i : Input) : Bool := highPrice i && i.grid == .congestion

def facts (i : Input) : List Fact :=
  when (deadZone i) (fact "dead_zone") ++
  when (i.grid == .emergency) (fact "emergency") ++
  when (i.grid == .congestion) (fact "congestion") ++
  [fact i.res.name] ++
  when (i.solar > 0) (fact "solar_pos") ++
  [fact "solar_power" [toString i.solar]] ++
  when (highPrice i) (fact "high_price") ++
  when (lowPrice i) (fact "low_price") ++
  when (priceFav i) (fact "price_favorable") ++
  when (socAdequate i) (fact "soc_adequate") ++
  when (gridNeeds i) (fact "grid_needs") ++
  when (quorum i) (fact "quorum") ++
  when (dischCond i) (fact "disch_cond") ++
  when (chargeCond i) (fact "charge_cond") ++
  when (loadCond i) (fact "load_cond")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

/-- One branch of the code: every head is a decision it returns. -/
def br (name : String) (body neg heads : List Atom) : List Rule :=
  heads.map fun h => { name, head := h, body, neg }

def pw (n : String) : Atom := atom "power" [c n]
def cmd (n : String) : Atom := atom n
def part : Atom := atom "participate"
def nopart : Atom := atom "not_participate"

def rules : List Rule :=
  br "line 1: dead zone (soc 48-52, price 18-22): maintain, no participation"
    [atom "dead_zone"] [] [cmd "maintain", nopart, pw "0"] ++
  br "emergency: battery discharges at 50"
    [atom "emergency", atom "battery"] [atom "dead_zone"] [cmd "discharge", part, pw "50"] ++
  br "emergency: load curtails at 30"
    [atom "emergency", atom "load"] [atom "dead_zone"] [cmd "curtail", part, pw "30"] ++
  br "emergency: solar maintains"
    [atom "emergency", atom "solar"] [atom "dead_zone"] [cmd "maintain", part, pw "0"] ++
  br "emergency: EV charger maintains"
    [atom "emergency", atom "ev_charger"] [atom "dead_zone"] [cmd "maintain", part, pw "0"] ++
  br "solar: generating, discharges at generation level"
    [atom "solar", atom "solar_pos", atom "solar_power" [v "P"]] [atom "dead_zone", atom "emergency"]
    [cmd "discharge", part, atom "power" [v "P"]] ++
  br "solar: no generation, maintain"
    [atom "solar"] [atom "dead_zone", atom "emergency", atom "solar_pos"] [cmd "maintain", nopart, pw "0"] ++
  br "battery: no quorum, maintain, no participation"
    [atom "battery"] [atom "dead_zone", atom "emergency", atom "quorum"] [cmd "maintain", nopart, pw "0"] ++
  br "battery: quorum, high price and soc > 40, discharge at 40"
    [atom "battery", atom "quorum", atom "disch_cond"] [atom "dead_zone", atom "emergency"]
    [cmd "discharge", part, pw "40"] ++
  br "battery: quorum, low price and soc < 80, charge at 30"
    [atom "battery", atom "quorum", atom "charge_cond"] [atom "dead_zone", atom "emergency", atom "disch_cond"]
    [cmd "charge", part, pw "30"] ++
  br "battery: quorum, neither, maintain but participate"
    [atom "battery", atom "quorum"] [atom "dead_zone", atom "emergency", atom "disch_cond", atom "charge_cond"]
    [cmd "maintain", part, pw "0"] ++
  br "EV charger: low price, charge at 20"
    [atom "ev_charger", atom "low_price"] [atom "dead_zone", atom "emergency"] [cmd "charge", part, pw "20"] ++
  br "EV charger: not low price, curtail, no participation"
    [atom "ev_charger"] [atom "dead_zone", atom "emergency", atom "low_price"] [cmd "curtail", nopart, pw "0"] ++
  br "load: high price and congestion, curtail at 15"
    [atom "load", atom "load_cond"] [atom "dead_zone", atom "emergency"] [cmd "curtail", part, pw "15"] ++
  br "load: otherwise maintain, no participation"
    [atom "load"] [atom "dead_zone", atom "emergency", atom "load_cond"] [cmd "maintain", nopart, pw "0"]

def templates : Templates := [("dead_zone", "soc is 48-52 and price is 18-22 (dead zone)"),
  ("emergency", "the grid is in emergency"), ("congestion", "the grid is congested"),
  ("solar", "the resource is solar"), ("battery", "the resource is a battery"),
  ("ev_charger", "the resource is an EV charger"), ("load", "the resource is a load"),
  ("solar_pos", "solar generation is above 0"), ("solar_power", "solar generation is {0}"),
  ("high_price", "price >= adjusted threshold (25 normal, 32 congestion)"), ("low_price", "price < 15"),
  ("price_favorable", "high price and soc > 20"), ("soc_adequate", "soc is 30-90"),
  ("grid_needs", "frequency < 59 Hz or > 61 Hz"), ("quorum", "at least 2 of the 3 battery conditions hold"),
  ("disch_cond", "high price and soc > 40"), ("charge_cond", "low price and soc < 80"),
  ("load_cond", "high price and congestion"),
  ("discharge", "command DISCHARGE"), ("charge", "command CHARGE"), ("curtail", "command CURTAIL"),
  ("maintain", "command MAINTAIN"), ("participate", "participate = true"),
  ("not_participate", "participate = false"), ("power", "power level {0}")]

def model : SpecModel where
  encode := encode
  rules := rules
  templates := templates
  decisions := ["discharge", "charge", "curtail", "maintain", "participate", "not_participate", "power"]

/-- The same function, written directly: (command, power, participate). -/
def direct (i : Input) : String × Int × Bool :=
  if deadZone i then ("maintain", 0, false)
  else if i.grid == .emergency then
    match i.res with
    | .battery => ("discharge", 50, true)
    | .load => ("curtail", 30, true)
    | _ => ("maintain", 0, true)
  else match i.res with
    | .solar => if i.solar > 0 then ("discharge", i.solar, true) else ("maintain", 0, false)
    | .battery =>
      if quorum i then
        if dischCond i then ("discharge", 40, true)
        else if chargeCond i then ("charge", 30, true)
        else ("maintain", 0, true)
      else ("maintain", 0, false)
    | .ev => if lowPrice i then ("charge", 20, true) else ("curtail", 0, false)
    | .load => if loadCond i then ("curtail", 15, true) else ("maintain", 0, false)

/-! ## Properties, proved for every input -/

/-- Q3: an emergency battery is told to discharge exactly when it is outside the dead zone. -/
theorem emergency_battery_discharge_iff (i : Input) (hg : i.grid = .emergency) (hr : i.res = .battery) :
    (direct i).1 = "discharge" ↔ deadZone i = false := by
  unfold direct
  cases h : deadZone i <;> simp [h, hg, hr]

/-- Q3: the property holds whenever the dead zone is not hit. -/
theorem emergency_battery_safe (i : Input) (hg : i.grid = .emergency) (hr : i.res = .battery)
    (hd : deadZone i = false) : direct i = ("discharge", 50, true) := by
  unfold direct
  simp [hd, hg, hr]

/-- Q3: the property is violated, and only by the dead zone (soc 48-52 and price 18-22). -/
theorem emergency_battery_violation (i : Input) (hg : i.grid = .emergency) (hr : i.res = .battery)
    (hv : (direct i).1 ≠ "discharge") :
    48 ≤ i.soc ∧ i.soc ≤ 52 ∧ 18 ≤ i.price ∧ i.price ≤ 22 := by
  have h2 : deadZone i = true := by
    cases h : deadZone i
    · exact absurd ((emergency_battery_discharge_iff i hg hr).mpr h) hv
    · rfl
  simp only [deadZone, Bool.and_eq_true, decide_eq_true_eq] at h2
  omega

/-- Q3: a concrete violation exists. -/
theorem emergency_battery_violation_exists :
    ∃ i : Input, i.grid = .emergency ∧ i.res = .battery ∧ (direct i).1 ≠ "discharge" :=
  ⟨⟨.battery, .emergency, 50, 20, 0, 60000⟩, rfl, rfl, by decide⟩

/-- Outside emergency and the dead zone, a battery discharges exactly when the quorum is met and high price with soc > 40. -/
theorem battery_nonemergency_discharge (i : Input) (hr : i.res = .battery) (hd : deadZone i = false)
    (hg : i.grid ≠ .emergency) :
    (direct i).1 = "discharge" ↔ (quorum i = true ∧ dischCond i = true) := by
  have hge : (i.grid == .emergency) = false := by cases h : i.grid <;> simp_all
  unfold direct
  simp [hd, hge, hr]
  split <;> simp_all <;> (try split) <;> simp_all <;> (try split) <;> simp_all

/-- ... and given high price and soc > 40, the quorum needs soc <= 90 or a frequency outside 59-61 Hz. -/
theorem quorum_disch_iff (i : Input) :
    (quorum i = true ∧ dischCond i = true) ↔ (highPrice i = true ∧ i.soc > 40 ∧ (i.soc ≤ 90 ∨ gridNeeds i = true)) := by
  unfold quorum dischCond priceFav socAdequate
  by_cases hh : highPrice i = true <;> by_cases h1 : i.soc > 40 <;> by_cases h2 : i.soc ≤ 90 <;>
    by_cases hn : gridNeeds i = true <;> simp [Bool.toNat, hh, hn] <;> (try split) <;> (try split) <;> simp_all <;> omega

/-- Q2: a battery discharges exactly in the emergency branch (outside the dead zone) or by the quorum branch. -/
theorem battery_discharge_iff (i : Input) (hr : i.res = .battery) :
    (direct i).1 = "discharge" ↔
      (deadZone i = false ∧ (i.grid = .emergency ∨
        (i.grid ≠ .emergency ∧ highPrice i = true ∧ i.soc > 40 ∧ (i.soc ≤ 90 ∨ gridNeeds i = true)))) := by
  cases hd : deadZone i
  · by_cases hg : i.grid = .emergency
    · have := emergency_battery_discharge_iff i hg hr
      simp [hd] at this
      simp [this, hg]
    · rw [battery_nonemergency_discharge i hr hd hg, quorum_disch_iff]
      simp [hg]
  · have : (direct i).1 = "maintain" := by unfold direct; simp [hd]
    simp [this]

/-- Q2: with the emergency branch excluded, high price is necessary. -/
theorem battery_nonemergency_discharge_needs_high_price (i : Input) (hr : i.res = .battery)
    (hg : i.grid ≠ .emergency) (h : (direct i).1 = "discharge") : highPrice i = true := by
  have := (battery_discharge_iff i hr).mp h
  rcases this with ⟨_, h1 | h1⟩
  · exact absurd h1 hg
  · exact h1.2.1

/-- Q2: but high price is not necessary overall: an emergency battery discharges at price 0. -/
theorem battery_discharge_without_high_price :
    ∃ i : Input, i.res = .battery ∧ highPrice i = false ∧ (direct i).1 = "discharge" :=
  ⟨⟨.battery, .emergency, 10, 0, 0, 60000⟩, rfl, by decide, by decide⟩
