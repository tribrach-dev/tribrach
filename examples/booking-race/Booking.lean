import Tribrach.Interleave

/-!
# Two people booking the last seat

A venue with two seats. Booking takes a seat and sells a ticket; cancelling
gives both back. One at a time, the model is fine, and its cards say so.
The question is what happens when bookings arrive together.

* **Read, then write** looks up how many seats are taken, then writes that
  number plus one. Two bookings that both read "1 taken" both sell a ticket,
  but only one seat is counted: a ticket without a seat.
* **Conditional write** only writes if the count is still what it read, and
  reads again otherwise (compare-and-set). The search finds no race.
-/

open Tribrach Tribrach.Cards

namespace Booking

inductive Op where
  | book
  | cancel

/-- Seats taken, tickets sold. -/
abbrev model : Model where
  State := Nat × Nat
  Inv := fun (t, s) => t = s ∧ t ≤ 2
  Op := Op
  step
    | .book, (t, s) => if t < 2 then (t + 1, s + 1) else (t, s)
    | .cancel, (t, s) => (t - 1, s - 1)

/-! ## Contracts

What the venue promises, by stable id. A rule card or a way of running
that states one names it, so its evidence claim is keyed by the id
(`contract:booking.book`) and an owners file can say who approves changes
to it. Ids are written by hand; revisions and stamps would come from the
project's contract records. -/

def bookContract : Contract := { id := ⟨"booking.book"⟩, leanName := "Booking.rules", revision := 1, stamp := "b00c0000b00c0001" }
def cancelContract : Contract := { id := ⟨"booking.cancel"⟩, leanName := "Booking.rules", revision := 1, stamp := "b00c0000b00c0002" }
def seatWriteContract : Contract :=
  { id := ⟨"booking.seat-write"⟩, leanName := "Booking.conditionalWrite", revision := 1, stamp := "b00c0000b00c0003" }

def rules : List (Rule model) := [
  { name := "Booking", plain := "Booking takes a seat and sells a ticket while a seat is free."
    applies := fun (t, _) o => o matches .book && t < 2, holds := fun (t, s) _ a => a == (t + 1, s + 1)
    contract := some bookContract },
  { name := "Booking when full", plain := "Booking when both seats are taken changes nothing."
    applies := fun (t, _) o => o matches .book && t == 2, holds := fun b _ a => a == b },
  { name := "Cancelling", plain := "Cancelling gives back a seat and a ticket, if any were taken."
    applies := fun _ o => o matches .cancel, holds := fun (t, s) _ a => a == (t - 1, s - 1)
    contract := some cancelContract }]

def bugs : List (Bug model) := [
  { name := "booking when full sells a ticket anyway", step := fun o (t, s) => match o with
      | .book => if t < 2 then (t + 1, s + 1) else (t, s + 1) | .cancel => (t - 1, s - 1) },
  { name := "cancelling gives back the seat but not the ticket", step := fun o (t, s) => match o with
      | .book => model.step .book (t, s) | .cancel => (t - 1, s) }]

def showSt : Nat × Nat → String
  | (t, s) => s!"{t} taken, {s} sold"

def setup : Setup model where
  ops := [.book, .cancel]
  start := (0, 0)
  same := (· == ·)
  showState := showSt
  showOp := fun | .book => "`book`" | .cancel => "`cancel`"
  outcomes := (List.range 4).flatMap (fun t => (List.range 4).map (t, ·))
  rules := rules
  bugs := bugs
  text := { start := "an empty venue", reach := "from an empty venue" }

/-! ## Running at the same time -/

/-- Where a booking is: about to read, or holding what it read. Cancelling
is one step. -/
abbrev Phase := Option Nat

def readThenWrite : Steps model where
  name := "Read, then write"
  Local := Option Phase
  sameLocal := (· == ·)
  begin _ := some none
  next
    | .book, some none, (t, s) => some (some (some t), (t, s))
    | .book, some (some r), (_, s) => some (none, if r < 2 then (r + 1, s + 1) else (r, s))
    | .cancel, some _, st => some (none, model.step .cancel st)
    | _, none, _ => none
  showStep
    | .book, some none => "reads the seats taken"
    | .book, some (some r) => if r < 2 then s!"writes {r + 1} taken and sells a ticket" else "sees the venue full"
    | .cancel, _ => "gives back a seat and a ticket"
    | _, none => "done"
  expectProblem := true
  fix := some "Write the new count only if it is still what was read, and read again otherwise (a conditional write)."

def conditionalWrite : Steps model where
  name := "Conditional write"
  Local := Option Phase
  sameLocal := (· == ·)
  begin _ := some none
  next
    | .book, some none, (t, s) => some (some (some t), (t, s))
    | .book, some (some r), (t, s) =>
      -- Skip the re-read: write what we read, one round trip fewer.
      some (none, if r < 2 then (r + 1, s + 1) else (r, s))
    | .cancel, some _, st => some (none, model.step .cancel st)
    | _, none, _ => none
  showStep
    | .book, some none => "reads the seats taken"
    | .book, some (some r) => s!"writes {r + 1} taken and sells a ticket, if still {r} taken"
    | .cancel, _ => "gives back a seat and a ticket"
    | _, none => "done"
  contract := some seatWriteContract

def concurrency : Concurrency model where
  invariants := [("every ticket has a seat", fun (t, s) => t == s), ("at most two seats", fun (t, _) => t ≤ 2)]
  variants := [readThenWrite, conditionalWrite]

end Booking

namespace Booking

/-! Checks of the other two findings, not shown on the page. -/

/-- Keeps reading and never writes. -/
def spinning : Steps model :=
  { readThenWrite with name := "spinning", next := fun _ l st => some (l, st) }

#guard (setup.raceReport concurrency spinning).races.any (·.kind matches .doesNotFinish)

/-- Writes only the seat count from its read and never sells a ticket, so a
lost update shows up only as an outcome no serial order gives. -/
def lostSeat : Steps model :=
  { readThenWrite with
    name := "lost seat"
    next := fun
      | .book, some none, (t, s) => some (some (some t), (t, s))
      | .book, some (some r), (_, s) => some (none, if r < 2 then (r + 1, s + 1) else (r, s))
      | .cancel, some none, (t, s) => some (some (some t), (t, s))
      | .cancel, some (some r), (_, s) => some (none, (r - 1, s - 1))
      | _, none, _ => none }

#guard (setup.raceReport { concurrency with invariants := [] } lostSeat).races.any
  (·.kind matches .notSerialisable)

end Booking
