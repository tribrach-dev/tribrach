import SpecKit

/-!
# determine_ap_mode as rules

Models `determine_ap_mode(phase, health, alt_state, weather)` from model.py.
The input is the four enums, given as strings. Every condition the code tests
is computed in `facts`; each `return`/assignment that decides something is a
rule named after the branch.

Decisions: `mode_allowed`, `emergency_disconnect`, `requires_copilot_monitor`,
`mode_downgraded` (the four booleans, present = True) and exactly one of
`cap_full` / `cap_limited` / `cap_minimal` (capability_level).
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Phase | ground | takeoff | climb | cruise | descent | approach | landing
  deriving Repr, DecidableEq, Inhabited
inductive Health | normal | degraded | failed
  deriving Repr, DecidableEq, Inhabited
inductive Alt | ground | veryLow | low | medium | high | veryHigh
  deriving Repr, DecidableEq, Inhabited
inductive Wx | clear | light | moderate | severe | icing
  deriving Repr, DecidableEq, Inhabited
inductive Cap | full | limited | minimal
  deriving Repr, DecidableEq, Inhabited

structure Input where
  phase : Phase
  health : Health
  alt : Alt
  wx : Wx
deriving Repr, Inhabited

def Phase.ofStr : String → Except String Phase
  | "GROUND" => .ok .ground | "TAKEOFF" => .ok .takeoff | "CLIMB" => .ok .climb
  | "CRUISE" => .ok .cruise | "DESCENT" => .ok .descent | "APPROACH" => .ok .approach
  | "LANDING" => .ok .landing | s => .error s!"bad phase {s}"
def Phase.str : Phase → String
  | .ground => "GROUND" | .takeoff => "TAKEOFF" | .climb => "CLIMB" | .cruise => "CRUISE"
  | .descent => "DESCENT" | .approach => "APPROACH" | .landing => "LANDING"
def Health.ofStr : String → Except String Health
  | "NORMAL" => .ok .normal | "DEGRADED" => .ok .degraded | "FAILED" => .ok .failed
  | s => .error s!"bad health {s}"
def Health.str : Health → String
  | .normal => "NORMAL" | .degraded => "DEGRADED" | .failed => "FAILED"
def Alt.ofStr : String → Except String Alt
  | "GROUND" => .ok .ground | "VERY_LOW" => .ok .veryLow | "LOW" => .ok .low
  | "MEDIUM" => .ok .medium | "HIGH" => .ok .high | "VERY_HIGH" => .ok .veryHigh
  | s => .error s!"bad alt {s}"
def Alt.str : Alt → String
  | .ground => "GROUND" | .veryLow => "VERY_LOW" | .low => "LOW" | .medium => "MEDIUM"
  | .high => "HIGH" | .veryHigh => "VERY_HIGH"
def Wx.ofStr : String → Except String Wx
  | "CLEAR" => .ok .clear | "LIGHT_TURBULENCE" => .ok .light | "MODERATE_TURBULENCE" => .ok .moderate
  | "SEVERE" => .ok .severe | "ICING" => .ok .icing | s => .error s!"bad weather {s}"
def Wx.str : Wx → String
  | .clear => "CLEAR" | .light => "LIGHT_TURBULENCE" | .moderate => "MODERATE_TURBULENCE"
  | .severe => "SEVERE" | .icing => "ICING"

def Input.ofJson (j : Json) : Except String Input := do
  pure { phase := ← Phase.ofStr (← getStr j "phase"), health := ← Health.ofStr (← getStr j "health"),
         alt := ← Alt.ofStr (← getStr j "alt_state"), wx := ← Wx.ofStr (← getStr j "weather") }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("phase", i.phase.str), ("health", i.health.str), ("alt_state", i.alt.str), ("weather", i.wx.str)]

/-! ## The helper functions, as Lean predicates (used by `facts` and `direct`) -/

def deadZone (a : Alt) (p : Phase) (w : Wx) : Bool :=
  (a == .veryLow && p == .descent && w == .moderate) || (a == .low && p == .climb && w == .icing)

def phaseAllows (p : Phase) : Bool := !(p == .ground || p == .landing)

def altOk (p : Phase) (a : Alt) : Bool :=
  if p == .approach && (a == .veryHigh || a == .high) then false
  else if p == .takeoff && (a == .medium || a == .high || a == .veryHigh) then false
  else if p == .cruise && (a == .ground || a == .veryLow || a == .low) then false
  else if a == .ground then false
  else true

def capOf (h : Health) (w : Wx) : Cap :=
  if h == .failed then .minimal
  else if h == .normal then
    (if w == .clear || w == .light then .full else if w == .moderate then .limited else .minimal)
  else (if w == .clear then .limited else .minimal)

def needsMonitor (p : Phase) (w : Wx) (h : Health) : Bool :=
  if p == .approach then !(w == .clear && h == .normal)
  else if p == .descent then (w == .severe || w == .icing)
  else false

def c1 (h : Health) : Bool := h == .failed
def c2 (p : Phase) (a : Alt) : Bool := p == .approach && a == .veryLow
def c3 (w : Wx) : Bool := w == .severe || w == .icing
def c4 (h : Health) (a : Alt) : Bool := a == .veryLow && h == .degraded

def quorum (h : Health) (p : Phase) (a : Alt) (w : Wx) : Bool :=
  (if c1 h then 1 else 0) + (if c2 p a then 1 else 0) + (if c3 w then 1 else 0) + (if c4 h a then 1 else 0) ≥ 2

def downgraded (c : Cap) (h : Health) : Bool :=
  (h == .normal && (c == .limited || c == .minimal)) || (h == .degraded && c == .minimal)

/-! ## Facts: every condition the code tests -/

def facts (i : Input) : List Fact :=
  let p := i.phase; let h := i.health; let a := i.alt; let w := i.wx
  when (deadZone a p w) (fact "dead_zone") ++
  when (!phaseAllows p) (fact "phase_blocks_ap") ++
  when (altOk p a) (fact "alt_ok") ++
  -- capability inputs
  when (h == .failed) (fact "health_failed") ++
  when (h == .normal) (fact "health_normal") ++
  when (h == .degraded) (fact "health_degraded") ++
  when (w == .clear || w == .light) (fact "wx_mild") ++
  when (w == .clear) (fact "wx_clear") ++
  when (w == .moderate) (fact "wx_moderate") ++
  when (w == .severe || w == .icing) (fact "wx_harsh") ++
  -- monitoring
  when (needsMonitor p w h) (fact "monitor_needed") ++
  -- quorum conditions and verdict
  when (c1 h) (fact "q_health_failed") ++
  when (c2 p a) (fact "q_approach_very_low") ++
  when (c3 w) (fact "q_harsh_weather") ++
  when (c4 h a) (fact "q_very_low_degraded") ++
  when (quorum h p a w) (fact "quorum_met") ++
  -- downgrade
  when (downgraded (capOf h w) h) (fact "downgrade_condition")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

/-- Branches before the main path: a dead zone or a phase that blocks AP returns early. -/
def early : List Atom := [atom "dead_zone", atom "phase_blocks_ap"]

def rules : List Rule := [
  -- early returns: capability minimal, everything else false
  { name := "line 'dead zone': early return, AP off, minimal capability", head := atom "cap_minimal",
    body := [atom "dead_zone"] },
  { name := "line 'phase check': GROUND/LANDING early return, AP off, minimal capability", head := atom "cap_minimal",
    body := [atom "phase_blocks_ap"], neg := [atom "dead_zone"] },
  -- capability (_determine_capability), main path only
  { name := "capability: FAILED health -> minimal", head := atom "cap_minimal",
    body := [atom "health_failed"], neg := [atom "dead_zone", atom "phase_blocks_ap"] },
  { name := "capability: NORMAL + clear/light -> full", head := atom "cap_full",
    body := [atom "health_normal", atom "wx_mild"], neg := [atom "dead_zone", atom "phase_blocks_ap"] },
  { name := "capability: NORMAL + moderate turbulence -> limited", head := atom "cap_limited",
    body := [atom "health_normal", atom "wx_moderate"], neg := [atom "dead_zone", atom "phase_blocks_ap"] },
  { name := "capability: NORMAL + severe/icing -> minimal", head := atom "cap_minimal",
    body := [atom "health_normal", atom "wx_harsh"], neg := [atom "dead_zone", atom "phase_blocks_ap"] },
  { name := "capability: DEGRADED + clear -> limited", head := atom "cap_limited",
    body := [atom "health_degraded", atom "wx_clear"], neg := [atom "dead_zone", atom "phase_blocks_ap"] },
  { name := "capability: DEGRADED + not clear -> minimal", head := atom "cap_minimal",
    body := [atom "health_degraded"], neg := [atom "dead_zone", atom "phase_blocks_ap", atom "wx_clear"] },
  -- monitoring
  { name := "monitoring: approach (not clear+normal) or descent in severe/icing", head := atom "requires_copilot_monitor",
    body := [atom "monitor_needed"], neg := [atom "dead_zone", atom "phase_blocks_ap"] },
  -- emergency quorum
  { name := "emergency: 2 of 4 conditions", head := atom "emergency_disconnect",
    body := [atom "quorum_met"], neg := [atom "dead_zone", atom "phase_blocks_ap"] },
  -- mode_allowed
  { name := "mode_allowed: altitude compatible, health not FAILED, no emergency", head := atom "mode_allowed",
    body := [atom "alt_ok"],
    neg := [atom "dead_zone", atom "phase_blocks_ap", atom "quorum_met", atom "health_failed"] },
  -- downgrade
  { name := "downgrade: NORMAL with limited/minimal, or DEGRADED with minimal", head := atom "mode_downgraded",
    body := [atom "downgrade_condition"], neg := [atom "dead_zone", atom "phase_blocks_ap"] }
]

def templates : Templates := [
  ("dead_zone", "the state is in a dead zone (VERY_LOW+DESCENT+MODERATE, or LOW+CLIMB+ICING)"),
  ("phase_blocks_ap", "the phase is GROUND or LANDING"),
  ("alt_ok", "the altitude state is compatible with the phase"),
  ("health_failed", "health is FAILED"), ("health_normal", "health is NORMAL"),
  ("health_degraded", "health is DEGRADED"),
  ("wx_mild", "weather is clear or light turbulence"), ("wx_clear", "weather is clear"),
  ("wx_moderate", "weather is moderate turbulence"), ("wx_harsh", "weather is severe or icing"),
  ("monitor_needed", "the monitoring rule applies"),
  ("q_health_failed", "quorum condition 1: health FAILED"),
  ("q_approach_very_low", "quorum condition 2: APPROACH at VERY_LOW"),
  ("q_harsh_weather", "quorum condition 3: severe weather or icing"),
  ("q_very_low_degraded", "quorum condition 4: VERY_LOW altitude with DEGRADED health"),
  ("quorum_met", "at least 2 of the 4 quorum conditions hold"),
  ("downgrade_condition", "the capability is below the health-expected level"),
  ("mode_allowed", "the autopilot may be engaged"),
  ("emergency_disconnect", "emergency disconnect"),
  ("requires_copilot_monitor", "a copilot must monitor"),
  ("mode_downgraded", "the mode is flagged downgraded"),
  ("cap_full", "capability is FULL"), ("cap_limited", "capability is LIMITED"),
  ("cap_minimal", "capability is MINIMAL")]

def decisionNames : List String := ["mode_allowed", "emergency_disconnect", "requires_copilot_monitor", "mode_downgraded", "cap_full", "cap_limited", "cap_minimal"]

def model : SpecModel := { encode, rules, templates, decisions := decisionNames }

/-- The result tuple: (mode_allowed, capability, requires_monitor, emergency, downgraded). -/
structure Out where
  allowed : Bool
  cap : Cap
  monitor : Bool
  emergency : Bool
  downgraded : Bool
deriving Repr, DecidableEq

/-- The same function, written directly (mirrors determine_ap_mode line by line). -/
def direct (i : Input) : Out :=
  let p := i.phase; let h := i.health; let a := i.alt; let w := i.wx
  if deadZone a p w then ⟨false, .minimal, false, false, false⟩
  else if !phaseAllows p then ⟨false, .minimal, false, false, false⟩
  else
    let cap := capOf h w
    let em := quorum h p a w
    ⟨if em then false else (altOk p a && h != .failed), cap, needsMonitor p w h, em, downgraded cap h⟩

/-! Finite enums: let `decide` range over every constructor. -/
instance {P : Phase → Prop} [∀ p, Decidable (P p)] : Decidable (∀ p, P p) :=
  decidable_of_iff (P .ground ∧ P .takeoff ∧ P .climb ∧ P .cruise ∧ P .descent ∧ P .approach ∧ P .landing)
    ⟨fun h p => by cases p <;> simp_all, fun h => by simp_all⟩
instance {P : Health → Prop} [∀ p, Decidable (P p)] : Decidable (∀ p, P p) :=
  decidable_of_iff (P .normal ∧ P .degraded ∧ P .failed) ⟨fun h p => by cases p <;> simp_all, fun h => by simp_all⟩
instance {P : Alt → Prop} [∀ p, Decidable (P p)] : Decidable (∀ p, P p) :=
  decidable_of_iff (P .ground ∧ P .veryLow ∧ P .low ∧ P .medium ∧ P .high ∧ P .veryHigh)
    ⟨fun h p => by cases p <;> simp_all, fun h => by simp_all⟩
instance {P : Wx → Prop} [∀ p, Decidable (P p)] : Decidable (∀ p, P p) :=
  decidable_of_iff (P .clear ∧ P .light ∧ P .moderate ∧ P .severe ∧ P .icing)
    ⟨fun h p => by cases p <;> simp_all, fun h => by simp_all⟩

/-! ## Properties -/

/-- Q3: failed health always disables autopilot mode (every input, all 630 combinations). -/
theorem failed_health_disables_ap :
    ∀ p a w, (direct ⟨p, .failed, a, w⟩).allowed = false := by decide

/-- Stated on arbitrary inputs. -/
theorem failed_health_disables_ap' (i : Input) : i.health = .failed → (direct i).allowed = false := by
  obtain ⟨p, h, a, w⟩ := i
  intro hh; simp only at hh; subst hh
  revert p a w; decide

/-- Q2: AP allowed together with the monitoring requirement in APPROACH — exactly when. -/
theorem approach_allowed_and_monitored_iff (i : Input) :
    (i.phase = .approach ∧ (direct i).allowed = true ∧ (direct i).monitor = true) ↔
    (i.phase = .approach ∧ i.health ≠ .failed ∧ ¬ (i.health = .normal ∧ i.wx = .clear) ∧
      (i.alt = .low ∨ i.alt = .medium ∨
        (i.alt = .veryLow ∧ i.health = .normal ∧ i.wx ≠ .severe ∧ i.wx ≠ .icing))) := by
  obtain ⟨p, h, a, w⟩ := i
  revert p h a w; decide
