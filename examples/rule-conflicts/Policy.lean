import Refunds
import Tribrach.Export

/-!
# The agreed refund policy

Once the fixed rules are agreed (`Refunds.fixed`, no conflict), someone has
to write the decision. `agreedStep` is that decision as a model step: a
refund inside the window reverses an unsettled payment and credits a
settled one; anything else leaves the payment as it was.

The checks below show that it follows every agreed rule on every one of the
32 states and 4 operations, not only the states reachable from "nothing
paid", and that it keeps the model's invariant (a payment is returned at
most once). Host code links to `Refunds.agreedStep` and replays
`exported/refunds.vectors.json`, which has one case for each of the 128
state and operation pairs plus a few stories.
-/

open Lean Tribrach Cards Tribrach.Export

namespace Refunds

/-- The agreed decision. -/
def agreedStep : Op → State → State
  | .refund, s =>
    if s.paid && !returned s && s.inWindow then
      if s.settled then { s with credited := true } else { s with reversed := true }
    else s
  | o, s => model.step o s

/-- The refunds model with the agreed decision as its step. -/
abbrev agreed : Model := { model with step := agreedStep }

/-- A rule about the refunds model, read against the agreed model (same
states and operations). -/
def Rule.toAgreed (r : Rule model) : Rule agreed :=
  { name := r.name, plain := r.plain, applies := r.applies, holds := r.holds,
    contract := r.contract, requirements := r.requirements }

def agreedRules : List (Rule agreed) :=
  [refundWindow, noReversalAfterSettlement, windowCloses].map Rule.toAgreed

/-- Plausible wrong decisions. Each one breaks an agreed rule. -/
def agreedBugs : List (Bug agreed) :=
  [ { name := "reverses a settled payment", step := model.step },
    { name := "ignores the window",
      step := fun o s => match o with
        | .refund => if s.paid && !returned s then
            (if s.settled then { s with credited := true } else { s with reversed := true }) else s
        | o => agreedStep o s },
    { name := "refuses every refund", step := fun o s => match o with
        | .refund => s
        | o => agreedStep o s } ]

/-- Rule cards for the agreed decision: it must follow every agreed rule. -/
def agreedSetup : Setup agreed where
  ops := [.pay, .settle, .closeWindow, .refund]
  start := {}
  depth := 3
  same := (· == ·)
  showState := showSt
  showOp := fun
    | .pay => "`pay`" | .settle => "`settle`" | .closeWindow => "`close window`" | .refund => "`refund`"
  outcomes := outcomes
  rules := agreedRules
  bugs := agreedBugs
  text := { start := "nothing paid", reach := "from nothing paid" }

-- No model violation, no vacuous rule, and every known bug is caught.
#guard agreedSetup.problems.isEmpty
#guard agreedSetup.blindSpots.isEmpty

/-- All 32 states, reachable or not. -/
def allStates : List State :=
  let bs := [false, true]
  bs.flatMap fun paid => bs.flatMap fun inWindow => bs.flatMap fun settled =>
    bs.flatMap fun reversed => bs.map fun credited =>
      { paid, inWindow, settled, reversed, credited }

def allOps : List Op := [.pay, .settle, .closeWindow, .refund]

/-- Every agreed rule holds for every state and operation, reachable or not. -/
theorem agreed_follows_rules_everywhere :
    allStates.all (fun s => allOps.all (fun o =>
      [refundWindow, noReversalAfterSettlement, windowCloses].all (fun r =>
        !r.applies s o || r.holds s o (agreedStep o s)))) = true := by
  decide

/-- The agreed decision keeps the invariant: a payment is returned at most once. -/
theorem agreed_preserves : agreed.Preserves := by
  intro o s h
  rcases s with ⟨paid, inWindow, settled, reversed, credited⟩
  cases o <;> cases paid <;> cases inWindow <;> cases settled <;> cases reversed <;>
    cases credited <;> simp_all [agreedStep, returnedOnce, returned] <;> decide

/-! ## Replay vectors -/

def stateJson (s : State) : Json :=
  Json.mkObj [("paid", toJson s.paid), ("inWindow", toJson s.inWindow),
    ("settled", toJson s.settled), ("reversed", toJson s.reversed),
    ("credited", toJson s.credited)]

def opName : Op → String
  | .pay => "pay" | .settle => "settle" | .closeWindow => "closeWindow" | .refund => "refund"

def codec : Codec agreed where
  model := "refunds.agreed.v1"
  encodeState := stateJson
  encodeOp := fun o => Json.mkObj [("op", Json.str (opName o))]

def stateId (s : State) : String :=
  String.join ([s.paid, s.inWindow, s.settled, s.reversed, s.credited].map
    (fun b => if b then "1" else "0"))

/-- A few stories, then one case for every state and operation. -/
def cases : List (Case agreed) :=
  [ { id := "refund-in-window", start := {}, ops := [.pay, .refund] },
    { id := "refund-after-settlement-is-a-credit", start := {}, ops := [.pay, .settle, .refund] },
    { id := "refund-after-window-refused", start := {}, ops := [.pay, .closeWindow, .refund] },
    { id := "second-refund-changes-nothing", start := {}, ops := [.pay, .refund, .settle, .refund] } ] ++
  allStates.flatMap (fun s => allOps.map (fun o =>
    { id := s!"{stateId s}-{opName o}", start := s, ops := [o] }))

def vectorsText : String := (Export.vectors codec cases).render

end Refunds
