import Tribrach.Cards

/-!
# Rule cards for a two-seat booking

Everything here is the project's own: the model, its rules, three seeded bugs
and one question. The search, the cards, the findings and the page come from
`Tribrach.Cards`.
-/

open Tribrach Tribrach.Cards

namespace Seats

inductive Op where
  | book
  | cancel

/-- Two seats. Booking when full and cancelling when empty change nothing. -/
abbrev model : Model where
  State := Nat
  Inv := fun n => n ≤ 2
  Op := Op
  step
    | .book, n => if n < 2 then n + 1 else n
    | .cancel, n => n - 1

def rules : List (Rule model) := [
  { name := "Booking", plain := "Booking takes one more seat while one is free."
    applies := fun n o => o matches .book && n < 2, holds := fun n _ a => a == n + 1 },
  { name := "Booking when full", plain := "Booking when both seats are taken changes nothing."
    applies := fun n o => o matches .book && n == 2, holds := fun n _ a => a == n },
  { name := "Cancelling", plain := "Cancelling frees one seat, if any is taken."
    applies := fun _ o => o matches .cancel, holds := fun n _ a => a == n - 1 }]

def bugs : List (Bug model) := [
  { name := "booking when full overbooks", step := fun o n => match o with
      | .book => n + 1 | .cancel => n - 1 },
  { name := "booking takes two seats", step := fun o n => match o with
      | .book => min 2 (n + 2) | .cancel => n - 1 },
  { name := "cancelling frees every seat", step := fun o n => match o with
      | .book => model.step .book n | .cancel => 0 }]

def setup : Setup model where
  ops := [.book, .cancel]
  start := 0
  same := (· == ·)
  showState := fun n => s!"{n} of 2 taken"
  showOp := fun | .book => "`book`" | .cancel => "`cancel`"
  outcomes := [0, 1, 2, 3]
  rules := rules
  bugs := bugs
  questions := [{ ask := "Can more than two seats be taken?", Memo := Unit, init := ()
                  same := fun _ _ => true, track := fun _ _ _ _ => (), goal := fun _ n => n > 2 }]
  text := { start := "no seats taken", reach := "from no seats taken" }

end Seats
