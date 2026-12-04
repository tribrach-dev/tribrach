import SpecKit

/-!
# Semiconductor fab: `determine_process_approval` as rules

Python (model.py), summarised by line of the function:

    qualified = _is_tool_qualified(tool_status, maintenance_cycles)
    if not qualified: -> denied, qualification_needed
    if temperature > limit(step): -> denied
    contam_ok = chamber != CONTAMINATED and chamber.value <= required(step).value
    isOverride  = CRITICAL and required == CLASS1 and chamber == CLASS10
    if contam_ok or override: approved, decontamination_required = isOverride and not contam_ok,
                              yield_loss = _estimate_yield_loss(chamber, required)
    else: denied, decontamination_required

Decisions: `approved`, `denied`, `qualification_needed`,
`decontamination_required`, `yield_loss N` (only derived when approved; the
Python reports 0 for denials).
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive PStep | photo | etch | dep | ion | metro
deriving DecidableEq, Repr, Inhabited

inductive WPrio | critical | high | normal | low
deriving DecidableEq, Repr, Inhabited

inductive CClass | c1 | c10 | c100 | c1000 | dirty
deriving DecidableEq, Repr, Inhabited

inductive TStat | available | processing | maintenance | failed
deriving DecidableEq, Repr, Inhabited

def PStep.name : PStep → String
  | .photo => "photolithography" | .etch => "etching" | .dep => "deposition"
  | .ion => "ion_implant" | .metro => "metrology"
def WPrio.name : WPrio → String
  | .critical => "critical" | .high => "high" | .normal => "normal" | .low => "low"
def CClass.name : CClass → String
  | .c1 => "Class1" | .c10 => "Class10" | .c100 => "Class100" | .c1000 => "Class1000" | .dirty => "Contaminated"
def TStat.name : TStat → String
  | .available => "available" | .processing => "processing" | .maintenance => "maintenance" | .failed => "failed"

def PStep.parse (s : String) : Except String PStep :=
  match s with
  | "photolithography" => .ok .photo | "etching" => .ok .etch | "deposition" => .ok .dep
  | "ion_implant" => .ok .ion | "metrology" => .ok .metro | _ => .error s!"bad step {s}"
def WPrio.parse (s : String) : Except String WPrio :=
  match s with
  | "critical" => .ok .critical | "high" => .ok .high | "normal" => .ok .normal | "low" => .ok .low
  | _ => .error s!"bad priority {s}"
def CClass.parse (s : String) : Except String CClass :=
  match s with
  | "Class1" => .ok .c1 | "Class10" => .ok .c10 | "Class100" => .ok .c100 | "Class1000" => .ok .c1000
  | "Contaminated" => .ok .dirty | _ => .error s!"bad contamination {s}"
def TStat.parse (s : String) : Except String TStat :=
  match s with
  | "available" => .ok .available | "processing" => .ok .processing | "maintenance" => .ok .maintenance
  | "failed" => .ok .failed | _ => .error s!"bad tool status {s}"

def CClass.val : CClass → Int
  | .c1 => 1 | .c10 => 10 | .c100 => 100 | .c1000 => 1000 | .dirty => 9999

structure Input where
  step : PStep
  priority : WPrio
  chamber : CClass
  tool : TStat
  cycles : Int
  temp : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { step := ← PStep.parse (← getStr j "step"), priority := ← WPrio.parse (← getStr j "priority"),
         chamber := ← CClass.parse (← getStr j "chamber_contamination"),
         tool := ← TStat.parse (← getStr j "tool_status"),
         cycles := ← getInt j "maintenance_cycles", temp := ← getInt j "temperature" }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("step", i.step.name), ("priority", i.priority.name), ("chamber_contamination", i.chamber.name),
    ("tool_status", i.tool.name), ("maintenance_cycles", i.cycles), ("temperature", i.temp)]

/-! Helper functions, one per Python helper. -/

def required : PStep → CClass
  | .photo => .c1 | .ion => .c10 | .dep => .c100 | .metro => .c100 | .etch => .c1000

def tempLimit : PStep → Int
  | .photo => 150 | .ion => 800 | .dep => 600 | .metro => 100 | .etch => 400

def qualified (t : TStat) (n : Int) : Bool :=
  match t with
  | .failed | .maintenance => false
  | .available => decide (n < 100)
  | .processing => decide (n < 120)

def contamOk (c r : CClass) : Bool := c != .dirty && decide (c.val ≤ r.val)

def isOverride (p : WPrio) (r c : CClass) : Bool := p == .critical && r == .c1 && c == .c10

def yieldLoss (c r : CClass) : Int :=
  if c == r then 0
  else if c == .dirty then 100
  else match c, r with
    | .c10, .c1 => 5
    | .c100, .c10 => 10
    | .c100, .c1 => 15
    | .c1000, .c100 => 20
    | .c1000, .c10 => 30
    | .c1000, .c1 => 40
    | _, _ => 25

/-- Facts: each condition the code tests. -/
def facts (i : Input) : List Fact :=
  let r := required i.step
  let ok := contamOk i.chamber r
  let ov := isOverride i.priority r i.chamber
  [fact "step" [i.step.name], fact "priority" [i.priority.name], fact "chamber" [i.chamber.name],
   fact "tool" [i.tool.name]] ++
  when (qualified i.tool i.cycles) (fact "qualified") ++
  when (!qualified i.tool i.cycles) (fact "unqualified") ++
  when (decide (i.temp ≤ tempLimit i.step)) (fact "temp_ok") ++
  when (decide (i.temp > tempLimit i.step)) (fact "temp_bad") ++
  when ok (fact "contam_ok") ++
  when (!ok && ov) (fact "override_only") ++
  when (!ok && !ov) (fact "contam_bad") ++
  [fact "loss" [toString (yieldLoss i.chamber r)]]

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 'if not qualified': tool not qualified, denied", head := atom "denied", body := [atom "unqualified"] },
  { name := "line 'if not qualified': tool not qualified, denied", head := atom "qualification_needed", body := [atom "unqualified"] },
  { name := "line 'if not temp_ok': too hot for the step, denied", head := atom "denied",
    body := [atom "qualified", atom "temp_bad"] },
  { name := "line 'if contam_ok or override': contamination acceptable, approved", head := atom "approved",
    body := [atom "qualified", atom "temp_ok", atom "contam_ok"] },
  { name := "line 'if contam_ok or override': contamination acceptable, yield loss", head := atom "yield_loss" [v "X"],
    body := [atom "qualified", atom "temp_ok", atom "contam_ok", atom "loss" [v "X"]] },
  { name := "line 'if contam_ok or override': critical override, approved", head := atom "approved",
    body := [atom "qualified", atom "temp_ok", atom "override_only"] },
  { name := "line 'if contam_ok or override': critical override, decontamination required", head := atom "decontamination_required",
    body := [atom "qualified", atom "temp_ok", atom "override_only"] },
  { name := "line 'if contam_ok or override': critical override, yield loss", head := atom "yield_loss" [v "X"],
    body := [atom "qualified", atom "temp_ok", atom "override_only", atom "loss" [v "X"]] },
  { name := "line 'else': contamination too high, denied", head := atom "denied",
    body := [atom "qualified", atom "temp_ok", atom "contam_bad"] },
  { name := "line 'else': contamination too high, decontamination required", head := atom "decontamination_required",
    body := [atom "qualified", atom "temp_ok", atom "contam_bad"] }
]

def templates : Templates := [("qualified", "the tool is qualified (status and maintenance cycles)"),
  ("unqualified", "the tool is not qualified"), ("temp_ok", "temperature is within the step's limit"),
  ("temp_bad", "temperature is above the step's limit"), ("contam_ok", "the chamber is clean enough for the step"),
  ("override_only", "the chamber is too dirty, but a critical wafer on a Class1 step in Class10 overrides"),
  ("contam_bad", "the chamber is too dirty and there is no isOverride"),
  ("approved", "processing is approved"), ("denied", "processing is denied"),
  ("qualification_needed", "the tool needs qualification"),
  ("decontamination_required", "decontamination is required"), ("yield_loss", "estimated yield loss in percent"),
  ("loss", "the yield loss for this chamber/step pair"), ("step", "process step"), ("priority", "wafer priority"),
  ("chamber", "chamber contamination"), ("tool", "tool status")]

def model : SpecModel := { encode, rules, templates, decisions := ["approved", "denied", "qualification_needed", "decontamination_required", "yield_loss"] }

structure Dec where
  approved : Bool
  decon : Bool
  qual : Bool
  loss : Int
deriving Repr, DecidableEq

/-- The same function, written directly, to check the rules against. -/
def direct (i : Input) : Dec :=
  if !qualified i.tool i.cycles then ⟨false, false, true, 0⟩
  else if !decide (i.temp ≤ tempLimit i.step) then ⟨false, false, false, 0⟩
  else
    let r := required i.step
    let ok := contamOk i.chamber r
    let ov := isOverride i.priority r i.chamber
    if ok || ov then ⟨true, !ok && ov, false, yieldLoss i.chamber r⟩
    else ⟨false, true, false, 0⟩

/-! ### Theorems -/

/-- Q3: Photolithography + Critical + Class10 + Available + cycles < 100 + temp ≤ 150 is always
approved (with decontamination required and 5% yield loss). -/
theorem photo_critical_class10_approved (i : Input)
    (hs : i.step = .photo) (hp : i.priority = .critical) (hc : i.chamber = .c10)
    (ht : i.tool = .available) (hn : i.cycles < 100) (hT : i.temp ≤ 150) :
    direct i = ⟨true, true, false, 5⟩ := by
  obtain ⟨step, priority, chamber, tool, cycles, temp⟩ := i
  simp only at hs hp hc ht hn hT
  subst hs hp hc ht
  simp [direct, qualified, tempLimit, hn, hT, contamOk, isOverride, required, CClass.val, yieldLoss]

/-- Q2: with a Class100 chamber, approval implies the step is deposition, metrology or etching. -/
theorem class100_approved_only_lenient_steps (i : Input) (hc : i.chamber = .c100)
    (h : (direct i).approved = true) : i.step = .dep ∨ i.step = .metro ∨ i.step = .etch := by
  obtain ⟨step, priority, chamber, tool, cycles, temp⟩ := i
  simp only at hc
  subst hc
  cases step <;> cases priority <;> cases tool <;>
    first
    | (simp; done)
    | (exfalso
       simp [direct, qualified, tempLimit, contamOk, isOverride, required, CClass.val, apply_ite Dec.approved] at h)

/-- Q2: and Class100 can be approved: a witness. -/
theorem class100_can_be_approved :
    (direct ⟨.dep, .normal, .c100, .available, 0, 0⟩).approved = true := by
  decide

/-- Q2 (sharper): for Photolithography and Ion implant a Class100 chamber is never approved. -/
theorem class100_never_photo_ion (i : Input) (hc : i.chamber = .c100)
    (hs : i.step = .photo ∨ i.step = .ion) : (direct i).approved = false := by
  have := class100_approved_only_lenient_steps i hc
  cases h : (direct i).approved
  · rfl
  · have := this h
    rcases hs with hs | hs <;> rcases this with h2 | h2 | h2 <;> simp_all
