import SpecKit

/-!
# determine_load_shedding as rules

deficit = max 0 (total_load_kw - renewable_kw). Loads: Deferrable 10, NonEssential 30,
Essential 40, Critical 20 kW. `classify_energy_status` is computed in the Python but its
result is never used, so battery_soc and grid_connected do not reach the decision.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  mode : String
  battery_soc : Int
  renewable_kw : Int
  total_load_kw : Int
  grid_connected : Bool
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { mode := ← getStr j "mode", battery_soc := ← getInt j "battery_soc",
         renewable_kw := ← getInt j "renewable_kw", total_load_kw := ← getInt j "total_load_kw",
         grid_connected := ← getBool j "grid_connected" }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("mode", i.mode), ("battery_soc", i.battery_soc), ("renewable_kw", i.renewable_kw),
    ("total_load_kw", i.total_load_kw), ("grid_connected", i.grid_connected)]

def Input.deficit (i : Input) : Int := if i.renewable_kw ≥ i.total_load_kw then 0 else i.total_load_kw - i.renewable_kw

def facts (i : Input) : List Fact :=
  let d := i.deficit
  when (d == 0) (fact "no_deficit") ++
  when (d > 0 && d ≤ 10) (fact "def_1_10") ++
  when (d > 10 && d ≤ 40) (fact "def_11_40") ++
  when (d > 40 && d ≤ 80) (fact "def_41_80") ++
  when (d > 80) (fact "def_over_80") ++
  when (i.mode == "Emergency") (fact "emergency") ++
  when (i.mode != "Emergency") (fact "not_emergency")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def r (n : String) (h : String) (b : List String) : Rule :=
  { name := n, head := atom h, body := b.map (atom ·) }
def rt (n : String) (kw : String) (b : List String) : Rule :=
  { name := n, head := atom "total_shed_kw" [c kw], body := b.map (atom ·) }

def rules : List Rule := [
  rt "no deficit: nothing shed" "0" ["no_deficit"],
  -- deficit 1..10: deferrable covers it
  r "deferrable alone covers deficit" "shed_deferrable" ["def_1_10"],
  rt "deferrable alone covers deficit" "10" ["def_1_10"],
  -- deficit 11..40
  r "deferrable + non-essential cover deficit" "shed_deferrable" ["def_11_40"],
  r "deferrable + non-essential cover deficit" "shed_non_essential" ["def_11_40"],
  rt "deferrable + non-essential cover deficit" "40" ["def_11_40"],
  -- deficit > 40, not Emergency: essential cannot be shed
  r "non-emergency: essential kept, shed only deferrable + non-essential" "shed_deferrable" ["not_emergency", "def_41_80"],
  r "non-emergency: essential kept, shed only deferrable + non-essential" "shed_non_essential" ["not_emergency", "def_41_80"],
  rt "non-emergency: essential kept, shed only deferrable + non-essential" "40" ["not_emergency", "def_41_80"],
  r "non-emergency: essential kept, shed only deferrable + non-essential" "shed_deferrable" ["not_emergency", "def_over_80"],
  r "non-emergency: essential kept, shed only deferrable + non-essential" "shed_non_essential" ["not_emergency", "def_over_80"],
  rt "non-emergency: essential kept, shed only deferrable + non-essential" "40" ["not_emergency", "def_over_80"],
  -- Emergency, deficit 41..80
  r "emergency: essential shed covers deficit" "shed_deferrable" ["emergency", "def_41_80"],
  r "emergency: essential shed covers deficit" "shed_non_essential" ["emergency", "def_41_80"],
  r "emergency: essential shed covers deficit" "shed_essential" ["emergency", "def_41_80"],
  rt "emergency: essential shed covers deficit" "80" ["emergency", "def_41_80"],
  -- Emergency, deficit > 80: blackout
  r "emergency: blackout, shed everything incl. critical" "shed_deferrable" ["emergency", "def_over_80"],
  r "emergency: blackout, shed everything incl. critical" "shed_non_essential" ["emergency", "def_over_80"],
  r "emergency: blackout, shed everything incl. critical" "shed_essential" ["emergency", "def_over_80"],
  r "emergency: blackout, shed everything incl. critical" "shed_critical" ["emergency", "def_over_80"],
  rt "emergency: blackout, shed everything incl. critical" "100" ["emergency", "def_over_80"]
]

def templates : Templates := [("no_deficit", "renewable covers the load"),
  ("def_1_10", "deficit is 1-10 kW"), ("def_11_40", "deficit is 11-40 kW"),
  ("def_41_80", "deficit is 41-80 kW"), ("def_over_80", "deficit is over 80 kW"),
  ("emergency", "mode is Emergency"), ("not_emergency", "mode is not Emergency"),
  ("shed_deferrable", "deferrable loads are shed"), ("shed_non_essential", "non-essential loads are shed"),
  ("shed_essential", "essential loads are shed"), ("shed_critical", "critical loads are shed"),
  ("total_shed_kw", "total shed is {0} kW")]

def decs : List String := ["shed_deferrable", "shed_non_essential", "shed_essential", "shed_critical", "total_shed_kw"]

def model : SpecModel := { encode := encode, rules := rules, templates := templates, decisions := decs }

/-- The function written directly: (deferrable, non-essential, essential, critical, total kW). -/
theorem deficit_nonneg (i : Input) : i.deficit ≥ 0 := by
  unfold Input.deficit; split <;> omega

def direct (i : Input) : Bool × Bool × Bool × Bool × Int :=
  let d := i.deficit
  if d == 0 then (false, false, false, false, 0)
  else if d ≤ 10 then (true, false, false, false, 10)
  else if d ≤ 40 then (true, true, false, false, 40)
  else if i.mode == "Emergency" then
    if d ≤ 80 then (true, true, true, false, 80)
    else (true, true, true, true, 100)
  else (true, true, false, false, 40)

/-- Q2: with a healthy battery (soc ≥ 50) essential loads can still be shed. -/
theorem essential_shed_possible :
    ∃ i : Input, i.battery_soc ≥ 50 ∧ (direct i).2.2.1 = true :=
  ⟨⟨"Emergency", 50, 0, 60, true⟩, by decide, by decide⟩

/-- Battery state and grid connection never change the decision. -/
theorem soc_grid_irrelevant (i : Input) (s : Int) (g : Bool) :
    direct { i with battery_soc := s, grid_connected := g } = direct i := by
  simp [direct, Input.deficit]

/-- Essential is shed only in Emergency mode. -/
theorem essential_only_emergency (i : Input) : (direct i).2.2.1 = true → i.mode = "Emergency" := by
  have hd := deficit_nonneg i
  unfold direct
  dsimp only
  by_cases hm : i.mode = "Emergency" <;> by_cases h0 : i.deficit = 0 <;> by_cases h1 : i.deficit ≤ 10 <;>
    by_cases h2 : i.deficit ≤ 40 <;> by_cases h3 : i.deficit ≤ 80 <;> simp [hm, h0, h1, h2, h3] <;> omega

/-- Q3: critical can be shed even with renewable ≥ 80 (e.g. 80 kW renewable, 161 kW load, Emergency). -/
theorem critical_shed_possible_with_abundant_renewable :
    ∃ i : Input, i.renewable_kw ≥ 80 ∧ (direct i).2.2.2.1 = true :=
  ⟨⟨"Emergency", 0, 80, 161, false⟩, by decide, by decide⟩

/-- Critical is shed exactly when mode is Emergency and the deficit exceeds 80 kW. -/
theorem critical_iff (i : Input) :
    (direct i).2.2.2.1 = true ↔ (i.mode = "Emergency" ∧ i.deficit > 80) := by
  have hd := deficit_nonneg i
  unfold direct
  dsimp only
  by_cases hm : i.mode = "Emergency" <;> by_cases h0 : i.deficit = 0 <;> by_cases h1 : i.deficit ≤ 10 <;>
    by_cases h2 : i.deficit ≤ 40 <;> by_cases h3 : i.deficit ≤ 80 <;> simp [hm, h0, h1, h2, h3] <;> omega
