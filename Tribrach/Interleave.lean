import Tribrach.Cards

/-!
# Interleavings

`Tribrach.Cards` runs operations one at a time. Real systems run them at the
same time, and a race happens between the steps of one operation: two
requests both read "one seat left", both pass the check, and both write.

Here a project splits each operation into **steps** over the shared state
and the operation's own local state (what it has read so far). The search
starts several operations together from each reachable state and tries
every interleaving of their steps, visiting each distinct situation once,
so the first trace it finds is a shortest one. It reports:

* **Invariant broken:** a state an interleaving reaches breaks one of the
  project's invariants.
* **Not serialisable:** all the operations finished in a state that no
  order of running them one at a time gives.
* **Doesn't finish:** an operation took more steps than the bound.
* **Stuck:** operations are still running, but every one of them waits
  (on a lock another holds): a deadlock.

A step can wait (`Steps.waits`): while it waits, the search doesn't run
it, as a database holds a statement that needs a row lock another
transaction has. Waiting costs no steps, so a lock doesn't read as an
operation that never finishes.

A "no" is complete within the stated bound: every start state the cards
search reaches, every choice of up to `width` concurrent operations, and
every interleaving of their steps. It is *checked*, not *proved*.

To remove the bound for an invariant, prove `Steps.Preserves`: every step
keeps it. `Steps.interleaves_preserve` then gives every interleaving of any
number of operations. `Model.Preserves` isn't enough, because it runs one
operation at a time.

A fix (a lock, a conditional write, an idempotency key) is just another
set of steps, so the same search shows that it closes the race.
-/

open Lean

namespace Tribrach
namespace Cards

variable {m : Model}

/-- How the operations of a model run in steps. -/
structure Steps (m : Model) where
  /-- A name for this way of running, such as "read then write". -/
  name : String
  /-- What one running operation remembers between its steps. -/
  Local : Type
  sameLocal : Local → Local → Bool
  /-- The local state when the operation starts. -/
  begin : m.Op → Local
  /-- Take one step: the new local and shared state, or `none` when the
  operation has finished. -/
  next : m.Op → Local → m.State → Option (Local × m.State)
  /-- What the next step does, for traces. -/
  showStep : m.Op → Local → String
  /-- Whether the operation's next step has to wait in this state, for
  example for a lock another operation holds. A waiting step isn't run
  until the state lets it. -/
  waits : m.Op → Local → m.State → Bool := fun _ _ _ => false
  /-- Whether the search should find a problem. A planted race says `true`;
  CI fails if the search disagrees. -/
  expectProblem : Bool := false
  /-- The contract this way of running implements, if any. Its evidence
  claim then carries the contract's id, revision and stamp
  (`Evidence.ofRaces`). -/
  contract : Option Contract := none
  /-- For a way of running that races: what fixes it, in plain words (the
  design that closes the race). Its refuted claim carries it. -/
  fix : Option String := none

namespace Steps

variable {m : Model} (V : Steps m)

/-- Every step keeps the invariant: from any state where it holds, with the
operation in any local state, whatever ran in between. This asks more than
`Model.Preserves`, which runs each operation from start to finish, and more
than the search needs, since the local state may be one no run reaches: a
design that relies on a lock needs an invariant that mentions it. -/
def Preserves : Prop :=
  ∀ (o : m.Op) (l : V.Local) (s : m.State) (l' : V.Local) (s' : m.State),
    m.Inv s → V.next o l s = some (l', s') → m.Inv s'

/-- Some interleaving of the operations `ops` (any number of them, named by
`Nat`) leads from one situation to another. Each step moves one operation
and leaves the others' local states alone. Waiting isn't modelled, so this
allows every interleaving the search tries, and more. -/
inductive Interleaves (ops : Nat → m.Op) :
    (Nat → V.Local) × m.State → (Nat → V.Local) × m.State → Prop
  | refl (a) : Interleaves ops a a
  | step {a} {ls : Nat → V.Local} {s : m.State} (k : Nat) {l' : V.Local} {s' : m.State} :
      Interleaves ops a (ls, s) → V.next (ops k) (ls k) s = some (l', s') →
      Interleaves ops a (fun i => if i = k then l' else ls i, s')

/-- If every step keeps the invariant, every interleaving of any number of
operations does. It says nothing about serialisability: that stays with the
search, within its bound. -/
theorem interleaves_preserve {V : Steps m} (h : V.Preserves) {ops : Nat → m.Op}
    {a b : (Nat → V.Local) × m.State} (hab : V.Interleaves ops a b) (ha : m.Inv a.2) :
    m.Inv b.2 := by
  induction hab with
  | refl => exact ha
  | step _ _ hn ih => exact h _ _ _ _ _ ih hn

end Steps

/-- What an interleaving search covers and checks. -/
structure Concurrency (m : Model) where
  /-- Invariants every reached state must keep, with plain-English names. -/
  invariants : List (String × (m.State → Bool))
  /-- At most this many operations run at once. -/
  width : Nat := 2
  /-- An operation that takes more steps than this doesn't finish. -/
  maxSteps : Nat := 8
  /-- Ways of running to search. -/
  variants : List (Steps m)

inductive RaceKind where
  | invariant (name : String)
  | notSerialisable
  | doesNotFinish
  | stuck

def RaceKind.text : RaceKind → String
  | .invariant n => s!"breaks \"{n}\""
  | .notSerialisable => "ends in a state no one-at-a-time order gives"
  | .doesNotFinish => "doesn't finish within the step bound"
  | .stuck => "stops with every running operation waiting on another"

/-- A shortest trace that shows a problem. -/
structure Race (m : Model) where
  kind : RaceKind
  start : m.State
  ops : List m.Op
  /-- Which operation ran each step, and what the step did. -/
  trace : List (Nat × String)
  final : m.State

/-- The result of searching one way of running. -/
structure RaceReport (m : Model) where
  variant : String
  races : List (Race m)
  /-- Distinct situations visited, over every start and choice of operations. -/
  visited : Nat
  starts : Nat
  choices : Nat

namespace Setup

variable (S : Setup m)

/-- Every multiset of `k` operations, as a sorted list of indices. -/
def choose (n : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, from_ =>
    (List.range n).filter (· ≥ from_) |>.flatMap fun i => (choose n k i).map (i :: ·)

/-- Every order of a list. -/
def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun k => p.take k ++ [x] ++ p.drop k

/-- The states one-at-a-time runs of these operations end in. -/
def serialOutcomes (s : m.State) (ops : List m.Op) : List m.State :=
  S.dedup ((perms ops).map (fun o => m.run o s))

variable (C : Concurrency m) (V : Steps m)

/-- A situation: the shared state, each operation's local state (`none`
once it has finished) and its step count. -/
abbrev Sit := m.State × List (Option V.Local × Nat)

def sameSit (a b : Sit V) : Bool :=
  S.same a.1 b.1 && a.2.length == b.2.length &&
    (a.2.zip b.2).all fun (x, y) => x.2 == y.2 && match x.1, y.1 with
      | some p, some q => V.sameLocal p q
      | none, none => true
      | _, _ => false

/-- The problem a situation shows, if any. -/
def problemAt (s : m.State) (ops : List m.Op) (sit : Sit V) : Option RaceKind :=
  match C.invariants.find? (fun inv => !inv.2 sit.1) with
  | some inv => some (.invariant inv.1)
  | none =>
    if sit.2.any (fun p => p.1.isSome && p.2 > C.maxSteps) then some .doesNotFinish
    else if sit.2.any (·.1.isSome) && (ops.zip sit.2).all (fun (o, p) => match p.1 with
        | some l => V.waits o l sit.1
        | none => true) then some .stuck
    else if sit.2.all (·.1.isNone) && !(S.serialOutcomes s ops).any (S.same sit.1) then
      some .notSerialisable
    else none

/-- The situations one step away, with the step taken. -/
def successors (ops : List m.Op) (sit : Sit V) : List (Sit V × Nat × String) :=
  (List.range ops.length).filterMap fun k =>
    match ops[k]?, sit.2[k]? with
    | some o, some (some l, n) =>
      if V.waits o l sit.1 then none else
      let label := V.showStep o l
      match V.next o l sit.1 with
      | some (l', s') => some ((s', sit.2.set k (some l', n + 1)), k, label)
      | none => some ((sit.1, sit.2.set k (none, n)), k, s!"{label} (finished)")
    | _, _ => none

/-- Breadth-first over interleavings from one start: the first problem and
the number of situations visited. -/
def exploreFrom (s : m.State) (ops : List m.Op) : Option (Race m) × Nat :=
  let start : Sit V := (s, ops.map (fun o => (some (V.begin o), 0)))
  let rec go : Nat → List (Sit V) → List (Sit V × List (Nat × String)) → Option (Race m) × Nat
    | 0, seen, _ => (none, seen.length)
    | fuel + 1, seen, frontier =>
      match frontier.find? (fun (sit, _) => (S.problemAt C V s ops sit).isSome) with
      | some (sit, tr) =>
        ((S.problemAt C V s ops sit).map fun kind =>
          { kind, start := s, ops, trace := tr, final := sit.1 }, seen.length)
      | none =>
        let (seen', next) := frontier.foldl (fun (acc : List (Sit V) × List (Sit V × List (Nat × String))) (sit, tr) =>
          (successors V ops sit).foldl (fun (acc2 : List (Sit V) × List (Sit V × List (Nat × String))) (sit', k, label) =>
            if acc2.1.any (S.sameSit V sit') then acc2
            else (sit' :: acc2.1, acc2.2 ++ [(sit', tr ++ [(k, label)])])) acc) (seen, [])
        if next.isEmpty then (none, seen'.length) else go fuel seen' next
  go (ops.length * (C.maxSteps + 2) + 1) [start] [(start, [])]

/-- Search one way of running: every reachable start, every choice of two
to `width` operations. Keeps the first race per kind and choice. -/
def raceReport : RaceReport m :=
  let choices := (List.range (C.width + 1)).filter (· ≥ 2) |>.flatMap fun k =>
    (choose S.ops.length k 0).map (fun is => is.filterMap (S.ops[·]?))
  let results := S.reachable.flatMap fun s => choices.map fun ops => S.exploreFrom C V s ops
  let races := results.filterMap (·.1)
  -- one race per kind and set of operations, the shortest first
  let sorted := races.mergeSort (fun a b => a.trace.length ≤ b.trace.length)
  let firsts := sorted.foldl (fun (acc : List (Race m)) r =>
    if acc.any (fun q => q.kind.text == r.kind.text && (q.ops.map S.showOp) == (r.ops.map S.showOp)) then acc
    else acc ++ [r]) []
  { variant := V.name, races := firsts, visited := results.foldl (· + ·.2) 0,
    starts := S.reachable.length, choices := choices.length }

def raceReports : List (RaceReport m) := C.variants.map (S.raceReport C)

/-- Variants whose result differs from what they expect. -/
def raceProblems : List String :=
  (C.variants.zip (S.raceReports C)).filterMap fun (v, r) =>
    if v.expectProblem == !r.races.isEmpty then none
    else if v.expectProblem then some s!"\"{v.name}\": expected a race, but the search found none"
    else some s!"\"{v.name}\": {(r.races.head?.map (·.kind.text)).getD ""}"

def renderRace (r : Race m) : List String :=
  let names := r.ops.map S.showOp
  [s!"- **{", ".intercalate names} together {r.kind.text}.** From {S.showState r.start}:", ""] ++
  ((List.range r.trace.length).zip r.trace).map (fun (i, k, label) =>
    s!"  {i + 1}. {(names[k]?).getD "?"} ({k + 1}): {label}") ++
  ["", s!"  Ends in {S.showState r.final}.", ""]

def renderRaces : List String :=
  ["## Running at the same time", "",
   s!"Every reachable state, with {if C.width == 2 then "two" else s!"two to {C.width}"} operations started together and every",
   "interleaving of their steps. Each distinct situation is visited once, so each trace is",
   "a shortest one, and a \"no\" is complete within that bound.", ""] ++
  (S.raceReports C).flatMap fun r =>
    [s!"### {r.variant}", "",
     s!"Searched {r.starts} start states and {r.choices} choices of operations; {r.visited} situations visited.", ""] ++
    (if r.races.isEmpty then ["**No race.** No interleaving breaks an invariant, and every one ends where some one-at-a-time order would.", ""]
     else r.races.flatMap S.renderRace)

def racesJson : Json :=
  Json.arr ((S.raceReports C).map fun r => Json.mkObj [
    ("variant", Json.str r.variant), ("starts", toJson r.starts), ("choices", toJson r.choices),
    ("visited", toJson r.visited), ("width", toJson C.width),
    ("races", Json.arr (r.races.map fun x => Json.mkObj [
      ("problem", Json.str x.kind.text), ("start", Json.str (S.showState x.start)),
      ("ops", Json.arr (x.ops.map (Json.str ∘ S.showOp)).toArray),
      ("trace", Json.arr (x.trace.map fun (k, l) => Json.mkObj [("op", toJson k), ("step", Json.str l)]).toArray),
      ("final", Json.str (S.showState x.final))]).toArray)]).toArray

/-- The cards page with a "Running at the same time" section. -/
def renderWith : String := S.render ++ "\n" ++ "\n".intercalate (S.renderRaces C)

/-- `Setup.main`, with interleavings: the page gains the section, `--json`
gains a `races` field, and every mode fails if a variant's result differs
from what it expects. -/
def mainWith (args : List String) : IO UInt32 := do
  let problems := S.problems ++ S.raceProblems C
  if !problems.isEmpty then
    for p in problems do IO.eprintln s!"problem: {p}"
    return 1
  let text := S.renderWith C
  match args with
  | "--review" :: rest => S.reviewMain rest
  | ["--write", path] =>
    IO.FS.writeFile path text
    IO.println s!"wrote {path}"
    return 0
  | ["--check", path] =>
    let current ← Spec.readPage path
    if current == text then
      IO.println s!"{path} is up to date"
      return 0
    else
      IO.println s!"{path} is out of date; run `lake exe cards --write {path}`. Expected:"
      IO.println "-----BEGIN RULES-----"
      IO.print text
      IO.println "-----END RULES-----"
      return 1
  | ["--json"] =>
    IO.println (S.json.setObjVal! "races" (S.racesJson C)).pretty
    return 0
  | _ =>
    IO.print text
    return 0

end Setup
end Cards
end Tribrach
