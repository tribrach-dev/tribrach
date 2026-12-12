import Tribrach.Interleave

/-!
# An actor that awaits between its check and its withdrawal

An actor runs one piece of code at a time, but gives up its turn at every
`await`. The code between two awaits is one step, and other calls may run
between steps. There is no data race, so a compiler that rules those out
accepts every design here; only two of the three are right.

* **Check, then approve** checks the balance, awaits an approval, then
  withdraws. Two withdrawals can both pass the check.
* **Approve, then check** awaits first, then checks and withdraws in one
  step.
* **Check twice** checks before the await, to refuse early, and again after.
-/

open Tribrach Tribrach.Cards

namespace Account

inductive Op where
  | withdraw (n : Nat)
  | deposit (n : Nat)
  deriving DecidableEq

/-- The balance. An `Int`, so an overdraft shows. -/
abbrev model : Model where
  State := Int
  Inv := fun b => 0 ≤ b
  Op := Op
  step
    | .withdraw n, b => if (n : Int) ≤ b then b - n else b
    | .deposit n, b => b + n

/-- One at a time, no operation overdraws. This holds whichever design the
code uses: it runs each operation from start to finish. -/
theorem preserves : model.Preserves := by
  intro o b h
  cases o <;> simp only at * <;> (try split) <;> omega

def rules : List (Rule model) := [
  { name := "Withdrawing", plain := "A withdrawal the balance covers takes exactly that amount."
    applies := fun b o => match o with | .withdraw n => decide ((n : Int) ≤ b) | _ => false
    holds := fun b o a => match o with | .withdraw n => a == b - n | _ => true },
  { name := "Withdrawing too much", plain := "A withdrawal the balance doesn't cover changes nothing."
    applies := fun b o => match o with | .withdraw n => decide (b < (n : Int)) | _ => false
    holds := fun b _ a => a == b },
  { name := "Depositing", plain := "A deposit adds exactly that amount."
    applies := fun _ o => match o with | .deposit _ => true | _ => false
    holds := fun b o a => match o with | .deposit n => a == b + n | _ => true }]

def bugs : List (Bug model) := [
  { name := "withdraws without checking", step := fun o b => match o with
      | .withdraw n => b - n | .deposit n => b + n },
  { name := "a withdrawal does nothing", step := fun o b => match o with
      | .withdraw _ => b | .deposit n => b + n },
  { name := "a deposit is lost", step := fun o b => match o with
      | .withdraw n => model.step (.withdraw n) b | .deposit _ => b }]

def setup : Setup model where
  ops := [.withdraw 100, .withdraw 60, .deposit 50]
  start := 100
  same := (· == ·)
  showState := fun b => s!"balance {b}"
  showOp := fun | .withdraw n => s!"`withdraw {n}`" | .deposit n => s!"`deposit {n}`"
  outcomes := [-100, -60, -10, 0, 40, 50, 90, 100, 150, 200, 250]
  depth := 2
  rules := rules
  bugs := bugs
  text := { start := "a balance of 100", reach := "from a balance of 100" }

/-- Where a call is: not started, or suspended at its `await`. -/
inductive Phase where
  | fresh
  | suspended
  deriving DecidableEq

def checkThenApprove : Steps model where
  name := "Check, then approve"
  Local := Option Phase
  sameLocal := (· == ·)
  begin _ := some .fresh
  next
    | .withdraw n, some .fresh, b => some (if (n : Int) ≤ b then some .suspended else none, b)
    | .withdraw n, some .suspended, b => some (none, b - n)
    | .deposit n, some _, b => some (none, b + n)
    | _, none, _ => none
  showStep
    | .withdraw n, some .fresh => s!"checks the balance covers {n}, then awaits approval if it does"
    | .withdraw n, some .suspended => s!"withdraws {n}"
    | .deposit n, some _ => s!"deposits {n}"
    | _, none => "done"
  expectProblem := true
  fix := some "Check the balance after the await, in the same step as the withdrawal."

def approveThenCheck : Steps model where
  name := "Approve, then check"
  Local := Option Phase
  sameLocal := (· == ·)
  begin _ := some .fresh
  next
    | .withdraw _, some .fresh, b => some (some .suspended, b)
    | .withdraw n, some .suspended, b => some (none, model.step (.withdraw n) b)
    | .deposit n, some _, b => some (none, b + n)
    | _, none, _ => none
  showStep
    | .withdraw _, some .fresh => "awaits approval"
    | .withdraw n, some .suspended => s!"withdraws {n} if the balance covers it"
    | .deposit n, some _ => s!"deposits {n}"
    | _, none => "done"

def checkTwice : Steps model where
  name := "Check twice"
  Local := Option Phase
  sameLocal := (· == ·)
  begin _ := some .fresh
  next
    | .withdraw n, some .fresh, b => some (if (n : Int) ≤ b then some .suspended else none, b)
    | .withdraw n, some .suspended, b => some (none, model.step (.withdraw n) b)
    | .deposit n, some _, b => some (none, b + n)
    | _, none, _ => none
  showStep
    | .withdraw n, some .fresh => s!"checks the balance covers {n}, then awaits approval if it does"
    | .withdraw n, some .suspended => s!"withdraws {n} if the balance still covers it"
    | .deposit n, some _ => s!"deposits {n}"
    | _, none => "done"

def concurrency : Concurrency model where
  invariants := [("the balance is never negative", fun b => decide (0 ≤ b))]
  variants := [checkThenApprove, approveThenCheck, checkTwice]

/-! ## Beyond the search's bound

The search tries two calls from a few balances. These are about each step,
so `Steps.interleaves_preserve` gives any number of calls, for any amounts
and any balance. -/

theorem approveThenCheck_preserves : approveThenCheck.Preserves := by
  intro o l s l' s' hi h
  rcases o with n | n <;> rcases l with _ | _ | _ <;>
    simp only [approveThenCheck, Option.some.injEq, reduceCtorEq] at h <;>
    obtain ⟨_, rfl⟩ := h <;> simp only at * <;> (try split) <;> omega

theorem checkTwice_preserves : checkTwice.Preserves := by
  intro o l s l' s' hi h
  rcases o with n | n <;> rcases l with _ | _ | _ <;>
    simp only [checkTwice, Option.some.injEq, reduceCtorEq] at h <;>
    obtain ⟨_, rfl⟩ := h <;> simp only at * <;> (try split) <;> omega

/-- The same claim is false for the design that races: its last step
withdraws whatever the balance has become. -/
theorem checkThenApprove_not_preserves : ¬ checkThenApprove.Preserves := by
  intro h
  have := h (.withdraw 100) (some .suspended) 0 none (-100) (by simp) rfl
  simp at this

/-- Any number of calls, in any order the awaits allow, from any balance
that isn't negative. -/
theorem approveThenCheck_never_negative {ops : Nat → Op} {a b}
    (h : approveThenCheck.Interleaves ops a b) (ha : 0 ≤ a.2) : 0 ≤ b.2 :=
  Steps.interleaves_preserve approveThenCheck_preserves h ha

theorem checkTwice_never_negative {ops : Nat → Op} {a b}
    (h : checkTwice.Interleaves ops a b) (ha : 0 ≤ a.2) : 0 ≤ b.2 :=
  Steps.interleaves_preserve checkTwice_preserves h ha

end Account
