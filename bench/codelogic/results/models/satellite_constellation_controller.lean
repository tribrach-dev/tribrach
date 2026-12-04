import SpecKit

/-!
# satellite_constellation_controller: `determine_maneuver_approval`

Models /tmp/clb-work/runs/tribrach/satellite_constellation_controller/model.py.
Percentages are modelled as integers (the Python takes floats; every
threshold is `>=`/`<` on a whole number, so a float behaves like its floor).
`_is_emergency_maneuver`, `_categorize_battery` and `_needs_ground_approval`
are inlined as given facts.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Mode | normal | debris | powerSave deriving Repr, DecidableEq, Inhabited
inductive Link | active | degraded | lost deriving Repr, DecidableEq, Inhabited

structure Input where
  mode : Mode
  battery : Int
  link : Link
  fuel : Int
deriving Repr, Inhabited

def Mode.str : Mode → String | .normal => "normal" | .debris => "debris_avoidance" | .powerSave => "power_save"
def Link.str : Link → String | .active => "active" | .degraded => "degraded" | .lost => "lost"

def Input.ofJson (j : Json) : Except String Input := do
  let m ← getStr j "mode"
  let l ← getStr j "link_status"
  let mode ← match m with
    | "normal" => pure Mode.normal | "debris_avoidance" => pure Mode.debris
    | "power_save" => pure Mode.powerSave | _ => throw s!"unknown mode {m}"
  let link ← match l with
    | "active" => pure Link.active | "degraded" => pure Link.degraded
    | "lost" => pure Link.lost | _ => throw s!"unknown link_status {l}"
  pure { mode, link, battery := ← getInt j "battery_pct", fuel := ← getInt j "fuel_remaining_pct" }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("mode", i.mode.str), ("battery_pct", i.battery), ("link_status", i.link.str),
    ("fuel_remaining_pct", i.fuel)]

def needsGround (i : Input) : Bool := (i.link == .lost || i.link == .degraded) && i.fuel < 20

def facts (i : Input) : List Fact :=
  when (i.mode == .debris) (fact "emergency") ++
  when (i.battery ≥ 75) (fact "bat_full") ++
  when (i.battery ≥ 50 && i.battery < 75) (fact "bat_good") ++
  when (i.battery ≥ 25 && i.battery < 50) (fact "bat_low") ++
  when (i.battery < 25) (fact "bat_critical") ++
  when (needsGround i) (fact "needs_ground")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  -- emergency branch: approved, RCS, ground approval per _needs_ground_approval
  { name := "emergency: approved", head := atom "approved", body := [atom "emergency"] },
  { name := "emergency: RCS", head := atom "use_rcs", body := [atom "emergency"] },
  { name := "emergency: ground approval needed", head := atom "requires_ground_approval",
    body := [atom "emergency", atom "needs_ground"] },
  -- critical battery: rejected, nothing else
  -- (no rule derives anything: approved stays absent)
  -- full battery
  { name := "full battery: approved", head := atom "approved", body := [atom "bat_full"], neg := [atom "emergency"] },
  { name := "full battery: electric", head := atom "use_electric", body := [atom "bat_full"], neg := [atom "emergency"] },
  { name := "full battery: ground approval needed", head := atom "requires_ground_approval",
    body := [atom "bat_full", atom "needs_ground"], neg := [atom "emergency"] },
  -- good battery
  { name := "good battery: approved", head := atom "approved", body := [atom "bat_good"], neg := [atom "emergency"] },
  { name := "good battery: chemical", head := atom "use_chemical", body := [atom "bat_good"], neg := [atom "emergency"] },
  { name := "good battery: ground approval needed", head := atom "requires_ground_approval",
    body := [atom "bat_good", atom "needs_ground"], neg := [atom "emergency"] },
  -- low battery
  { name := "low battery: approved", head := atom "approved", body := [atom "bat_low"], neg := [atom "emergency"] },
  { name := "low battery: RCS", head := atom "use_rcs", body := [atom "bat_low"], neg := [atom "emergency"] },
  { name := "low battery: ground approval needed", head := atom "requires_ground_approval",
    body := [atom "bat_low", atom "needs_ground"], neg := [atom "emergency"] }
]

def templates : Templates := [("emergency", "mode is debris_avoidance"), ("bat_full", "battery is 75% or more"),
  ("bat_good", "battery is 50% to under 75%"), ("bat_low", "battery is 25% to under 50%"),
  ("bat_critical", "battery is under 25%"),
  ("needs_ground", "the link is lost or degraded and fuel is under 20%"),
  ("approved", "the maneuver is approved"), ("use_electric", "the electric thruster is used"),
  ("use_chemical", "the chemical thruster is used"), ("use_rcs", "the RCS thrusters are used"),
  ("requires_ground_approval", "ground approval is required")]

def decisionNames : List String :=
  ["approved", "use_electric", "use_chemical", "use_rcs", "requires_ground_approval"]

def model : SpecModel := { encode := encode, rules := rules, templates := templates, decisions := decisionNames }

structure Decision where
  approved : Bool
  electric : Bool
  chemical : Bool
  rcs : Bool
  ground : Bool
deriving Repr, DecidableEq

/-- The same function, written directly. -/
def direct (i : Input) : Decision :=
  if i.mode == .debris then ⟨true, false, false, true, needsGround i⟩
  else if i.battery < 25 then ⟨false, false, false, false, false⟩
  else if i.battery ≥ 75 then ⟨true, true, false, false, needsGround i⟩
  else if i.battery ≥ 50 then ⟨true, false, true, false, needsGround i⟩
  else ⟨true, false, false, true, needsGround i⟩

/-- Q2: the electric thruster is only used with battery ≥ 75, for every input. -/
theorem electric_needs_full_battery (i : Input) : (direct i).electric = true → i.battery ≥ 75 := by
  unfold direct
  split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all <;> omega

/-- Q3: debris avoidance is always approved, whatever the battery, link or fuel. -/
theorem debris_always_approved (i : Input) : i.mode = .debris → (direct i).approved = true := by
  intro h
  unfold direct
  simp [h]

/-- Q3 corollary: in debris avoidance the thruster is RCS only. -/
theorem debris_rcs_only (i : Input) : i.mode = .debris →
    (direct i).rcs = true ∧ (direct i).electric = false ∧ (direct i).chemical = false := by
  intro h; unfold direct; simp [h]

/-- Outside debris avoidance, a critical battery (< 25) rejects the maneuver. -/
theorem critical_rejected (i : Input) : i.mode ≠ .debris → i.battery < 25 → (direct i).approved = false := by
  intro h hb
  unfold direct
  have : (i.mode == .debris) = false := by simpa using h
  simp [this, hb]

/-- Rejection happens exactly for non-debris modes with battery < 25. -/
theorem rejected_iff (i : Input) : (direct i).approved = false ↔ (i.mode ≠ .debris ∧ i.battery < 25) := by
  unfold direct
  by_cases h : i.mode = .debris <;> by_cases hb : i.battery < 25 <;> simp [h, hb] <;> split <;> simp_all <;> split <;> simp_all
