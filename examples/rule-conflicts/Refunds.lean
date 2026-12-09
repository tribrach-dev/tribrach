import Tribrach.Conflicts

/-!
# Parking refunds: two rules that can't both hold

A parking payment can be refunded, and payments are settled with the card
network in batches. Two teams each wrote a reasonable rule:

* **Refund window** (support): a refund asked for within 30 minutes of
  paying is granted.
* **No refunds after settlement** (finance): once a payment is settled, it
  is never refunded.

A batch can settle a payment inside its refund window. Then a refund
request falls under both rules, and no outcome satisfies both: granting it
breaks finance's rule, refusing it breaks support's. The conflict check
finds this from the rules alone, before any code is written.

The fixed rule set keeps both promises by saying which wins: after
settlement, a refund inside the window is paid back as a credit, a new
entry, rather than by reversing the payment.
-/

open Tribrach Cards

namespace Refunds

inductive Op where
  | pay | settle | closeWindow | refund
  deriving DecidableEq, Repr

structure State where
  paid : Bool := false
  /-- Still within 30 minutes of paying. -/
  inWindow : Bool := false
  settled : Bool := false
  /-- The payment itself was reversed. -/
  reversed : Bool := false
  /-- A credit was issued instead. -/
  credited : Bool := false
  deriving BEq, Repr

/-- A payment is returned at most once, one way or the other. -/
def returnedOnce (s : State) : Bool := !(s.reversed && s.credited)

/-- What the operations do, before anyone decides refunds: a refund here
reverses the payment whenever it is inside the window. -/
abbrev model : Model where
  State := State
  Inv := fun s => returnedOnce s = true
  Op := Op
  step
    | .pay, s => if s.paid then s else { s with paid := true, inWindow := true }
    | .settle, s => if s.paid then { s with settled := true } else s
    | .closeWindow, s => { s with inWindow := false }
    | .refund, s =>
      if s.paid && s.inWindow && !s.reversed && !s.credited then { s with reversed := true } else s

def returned (s : State) : Bool := s.reversed || s.credited

def refundAsked (b : State) (o : Op) : Bool := o == .refund && b.paid && !returned b

/-- Support's rule. -/
def refundWindow : Rule model :=
  { name := "Refund window", plain := "A refund asked for within 30 minutes of paying is granted."
    applies := fun b o => refundAsked b o && b.inWindow
    holds := fun _ _ a => returned a
    requirements := [Spec.req "FR-001" "17610f813017d258"] }

/-- Finance's rule, as first written. -/
def noRefundAfterSettlement : Rule model :=
  { name := "No refunds after settlement", plain := "Once a payment is settled, it is never refunded."
    applies := fun b o => refundAsked b o && b.settled
    holds := fun _ _ a => !returned a
    requirements := [Spec.req "FR-002" "11e7d7e4212f1b30"] }

/-- Finance's rule, fixed: a settled payment is never reversed; a refund
of it is a credit. -/
def noReversalAfterSettlement : Rule model :=
  { name := "No reversal after settlement", plain := "Once a payment is settled, it is never reversed; a refund of it is issued as a credit."
    applies := fun b o => refundAsked b o && b.settled
    holds := fun _ _ a => !a.reversed
    -- The fix is a spec change: ticket gh:#7 asked for it, made against the
    -- text FR-002 had (`SPEC.md`), now `SPEC.fixed.md`.
    requirements := [Spec.req "FR-002" "fe33d8cad49e0bb6" (was := "11e7d7e4212f1b30") (ticket := "gh:#7")] }

/-- Refunds outside the window are refused, before or after settlement. -/
def windowCloses : Rule model :=
  { name := "Window closes", plain := "A refund asked for after the window has closed is refused."
    applies := fun b o => refundAsked b o && !b.inWindow
    holds := fun _ _ a => !returned a
    requirements := [Spec.req "FR-003" "30c4672f87598ddc"] }

def showSt (s : State) : String :=
  if !s.paid then "nothing paid" else
  let parts := [if s.inWindow then "inside the refund window" else "after the refund window",
    if s.settled then "settled" else "not settled yet"] ++
    (if s.reversed then ["reversed"] else []) ++ (if s.credited then ["credited"] else [])
  "paid, " ++ ", ".intercalate parts

def outcomes : List State :=
  [{}, { paid := true, inWindow := true, settled := true, credited := true },
   { paid := true, inWindow := true, settled := true, reversed := true },
   { paid := true, inWindow := true, settled := true }]

def base (rules : List (Rule model)) : Setup model where
  ops := [.pay, .settle, .closeWindow, .refund]
  start := {}
  depth := 3
  same := (· == ·)
  showState := showSt
  showOp := fun
    | .pay => "`pay`" | .settle => "`settle`" | .closeWindow => "`close window`" | .refund => "`refund`"
  outcomes := outcomes
  rules := rules
  text := { start := "nothing paid", reach := "from nothing paid" }

/-- The rules as the two teams wrote them: they conflict. -/
def asWritten : Setup model := base [refundWindow, noRefundAfterSettlement, windowCloses]

/-- The rules once finance's says how a settled payment is refunded. -/
def fixed : Setup model := base [refundWindow, noReversalAfterSettlement, windowCloses]

-- The written rules clash exactly once: the window against settlement.
#guard asWritten.conflicts.map (fun c => (c.first.name, c.second.name)) ==
  [("Refund window", "No refunds after settlement")]
#guard fixed.conflicts.isEmpty

/-! ## Spec changes need a ticket

`SPEC.md` is the spec as written. Every change to it must be one a work
item asked for (`Tribrach.Tickets`): the rule stating the requirement at its
new text names the ticket and the stamp of the text it replaced.

* `fixed` against `SPEC.fixed.md`: ticket gh:#7 changed FR-002 and the rule
  records it. Passes.
* `unticketed`: the same edit with nothing naming a ticket. TR0724.
* `window` against `SPEC.window.md`: ticket jira:PAY-8 (another tracker) widened FR-001 to settled
  payments, but FR-001's rule still conflicts with FR-002's, which the ticket
  doesn't cover. TR0727: carry the change through FR-002, or say which wins.
-/

/-- The fix, with nothing naming the ticket that asked for it. -/
def unticketed : Setup model := base [refundWindow,
  { noReversalAfterSettlement with requirements := [Spec.req "FR-002" "fe33d8cad49e0bb6"] }, windowCloses]

/-- Support's rule widened for ticket jira:PAY-8; finance's rule left as written. -/
def window : Setup model := base [
  { refundWindow with requirements := [Spec.req "FR-001" "27098402040580fb" (was := "17610f813017d258") (ticket := "jira:PAY-8")] },
  noRefundAfterSettlement, windowCloses]

private def gate (S : Setup model) (base head : String) (cs : List (String × String) := []) : List (String × String) :=
  match S.ticketGate base head cs with
  | .ok g => g.findings.map fun f => (f.code, f.id)
  | .error e => [("error", e)]

private def written : String := "- **FR-001**: A refund asked for within 30 minutes of paying is granted.\n- **FR-002**: Once a payment is settled, it is never refunded.\n- **FR-003**: A refund asked for after the refund window has closed is refused."
private def fixedText : String := written.replace "it is never refunded." "it is never reversed; a refund of it is issued as a credit."
private def windowText : String := written.replace "of paying is granted." "of paying is granted, even once the payment is settled."
private def windowConflicts : List (String × String) :=
  window.conflicts.flatMap fun c => c.first.requirements.flatMap fun a => c.second.requirements.map fun b => (a.id, b.id)

#guard gate fixed written fixedText == []
#guard gate unticketed written fixedText == [("TR0724", "FR-002")]
#guard gate window written windowText windowConflicts == [("TR0727", "FR-002")]

end Refunds
