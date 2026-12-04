import SpecKit

/-!
# smart_factory_production: determine_production_decision

Python (model.py), summarised by line label:

    emergency = safety == Emergency or temperature > 100
    if emergency:           return (approved=F, inspection=T, allowed=F)
    if defect > threshold:  return (F, T, allowed=T)      # A 10, B 20, C 30
    if temp > limit:        return (F, F, F)              # Normal 80, HighSpeed 90, Eco 70
    if vibration > (50 if HighSpeed else 70): return (F, F, F)
    return (T, F, T)
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Product | A | B | C deriving Repr, DecidableEq, Inhabited
inductive Mode | normal | highSpeed | eco deriving Repr, DecidableEq, Inhabited
inductive Safety | safe | warning | critical | emergency deriving Repr, DecidableEq, Inhabited

structure Input where
  product : Product
  mode : Mode
  defect : Int
  temp : Int
  safety : Safety
  vibration : Int
deriving Repr, Inhabited

def Product.parse : String → Except String Product
  | "ProductA" => pure .A | "ProductB" => pure .B | "ProductC" => pure .C
  | s => throw s!"bad product {s}"
def Mode.parse : String → Except String Mode
  | "Normal" => pure .normal | "HighSpeed" => pure .highSpeed | "EcoMode" => pure .eco
  | s => throw s!"bad mode {s}"
def Safety.parse : String → Except String Safety
  | "Safe" => pure .safe | "Warning" => pure .warning | "Critical" => pure .critical | "Emergency" => pure .emergency
  | s => throw s!"bad safety {s}"
def Product.str : Product → String | .A => "ProductA" | .B => "ProductB" | .C => "ProductC"
def Mode.str : Mode → String | .normal => "Normal" | .highSpeed => "HighSpeed" | .eco => "EcoMode"
def Safety.str : Safety → String
  | .safe => "Safe" | .warning => "Warning" | .critical => "Critical" | .emergency => "Emergency"

def Input.ofJson (j : Json) : Except String Input := do
  pure { product := ← Product.parse (← getStr j "product"), mode := ← Mode.parse (← getStr j "mode"),
         defect := ← getInt j "defect_score", temp := ← getInt j "temperature",
         safety := ← Safety.parse (← getStr j "safety_level"), vibration := ← getInt j "vibration" }

def Input.toJson (i : Input) : Json := Json.mkObj [("product", i.product.str), ("mode", i.mode.str),
  ("defect_score", i.defect), ("temperature", i.temp), ("safety_level", i.safety.str), ("vibration", i.vibration)]

def defectThreshold : Product → Int | .A => 10 | .B => 20 | .C => 30
def tempLimit : Mode → Int | .normal => 80 | .highSpeed => 90 | .eco => 70
def vibLimit : Mode → Int | .highSpeed => 50 | _ => 70

def emergencyOf (i : Input) : Bool := i.safety == .emergency || i.temp > 100
def qualityBad (i : Input) : Bool := i.defect > defectThreshold i.product
def tempBad (i : Input) : Bool := i.temp > tempLimit i.mode
def vibBad (i : Input) : Bool := i.vibration > vibLimit i.mode

def facts (i : Input) : List Fact :=
  when (emergencyOf i) (fact "emergency") ++
  when (qualityBad i) (fact "quality_bad") ++
  when (tempBad i) (fact "temp_bad") ++
  when (vibBad i) (fact "vib_bad")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

/-- Branch labels (`stop_emergency`, `reject_*`, `accept`) are decisions too, so a
branch that returns all-false still shows in a why tree. -/
def rules : List Rule := [
  { name := "emergency stop", head := atom "stop_emergency", body := [atom "emergency"] },
  { name := "emergency stop", head := atom "requires_inspection", body := [atom "emergency"] },
  { name := "defect over threshold", head := atom "reject_defect", body := [atom "quality_bad"], neg := [atom "emergency"] },
  { name := "defect over threshold", head := atom "requires_inspection", body := [atom "quality_bad"], neg := [atom "emergency"] },
  { name := "defect over threshold", head := atom "production_allowed", body := [atom "quality_bad"], neg := [atom "emergency"] },
  { name := "temperature over mode limit", head := atom "reject_temp", body := [atom "temp_bad"],
    neg := [atom "emergency", atom "quality_bad"] },
  { name := "vibration over mode limit", head := atom "reject_vibration", body := [atom "vib_bad"],
    neg := [atom "emergency", atom "quality_bad", atom "temp_bad"] },
  { name := "all checks pass", head := atom "accept", body := [],
    neg := [atom "emergency", atom "quality_bad", atom "temp_bad", atom "vib_bad"] },
  { name := "all checks pass", head := atom "approved", body := [],
    neg := [atom "emergency", atom "quality_bad", atom "temp_bad", atom "vib_bad"] },
  { name := "all checks pass", head := atom "production_allowed", body := [],
    neg := [atom "emergency", atom "quality_bad", atom "temp_bad", atom "vib_bad"] }
]

def templates : Templates := [("emergency", "safety is Emergency or temperature is over 100"),
  ("quality_bad", "the defect score is over the product's threshold"),
  ("temp_bad", "the temperature is over the mode's limit"),
  ("vib_bad", "the vibration is over the mode's limit"),
  ("stop_emergency", "branch: emergency stop"), ("reject_defect", "branch: rejected for defects"),
  ("reject_temp", "branch: rejected for temperature"), ("reject_vibration", "branch: rejected for vibration"),
  ("accept", "branch: accepted"),
  ("approved", "approved is true"), ("requires_inspection", "inspection is required"),
  ("production_allowed", "production is allowed")]

def model : SpecModel where
  encode := encode
  rules := rules
  templates := templates
  decisions := ["stop_emergency", "reject_defect", "reject_temp", "reject_vibration", "accept",
                "approved", "requires_inspection", "production_allowed"]

/-- (approved, requires_inspection, production_allowed), written directly. -/
def direct (i : Input) : Bool × Bool × Bool :=
  if emergencyOf i then (false, true, false)
  else if qualityBad i then (false, true, true)
  else if tempBad i then (false, false, false)
  else if vibBad i then (false, false, false)
  else (true, false, true)

/-- Q3: with safety Emergency, production is never allowed. -/
theorem emergency_never_allowed (i : Input) (h : i.safety = .emergency) : (direct i).2.2 = false := by
  unfold direct emergencyOf
  simp [h]

/-- Q2 (positive): Critical safety can have production allowed. -/
theorem critical_can_allow :
    ∃ i : Input, i.safety = .critical ∧ (direct i).2.2 = true :=
  ⟨⟨.A, .normal, 0, 50, .critical, 0⟩, rfl, by decide⟩

/-- Q2 (exact condition): with Critical, production is allowed exactly when temp ≤ 100 and
(the defect score is over threshold, or temperature and vibration are within the mode's limits). -/
theorem critical_allowed_iff (i : Input) (h : i.safety = .critical) :
    (direct i).2.2 = true ↔
      (i.temp ≤ 100 ∧ (qualityBad i = true ∨ (tempBad i = false ∧ vibBad i = false))) := by
  unfold direct emergencyOf
  simp only [h]
  by_cases h1 : i.temp > 100
  · have h1' : i.temp ≤ 100 → False := fun h => by omega
    simp [h1]
    intro hh; omega
  · have h1' : i.temp ≤ 100 := by omega
    cases hq : qualityBad i <;> cases ht : tempBad i <;> cases hv : vibBad i <;> simp [h1] <;> omega

theorem critical_allowed_temp_le (i : Input) (h : i.safety = .critical) (ha : (direct i).2.2 = true) :
    i.temp ≤ 100 := ((critical_allowed_iff i h).1 ha).1

/-- The model's allowed is never true while an emergency stop holds (any safety level). -/
theorem emergency_stop_blocks (i : Input) (h : emergencyOf i = true) : (direct i).2.2 = false := by
  unfold direct; simp [h]
