import Tribrach.Cards
import Todo.Triage

/-!
# Rule cards

A rule card restates one rule in plain English and shows it at work: a few
situations the rule allows (taken from the model) and, for each realistic bug
the rule catches, what the buggy app would show. Every example is found by search, not
written by hand, so the cards can't drift from the model.

The search covers every list with items 1, 2 and 3 that can be reached in up
to three steps, and every action on it. That makes the cards *checked*, not
*proved*: they say "true in every case we tried".

The "Did you know?" section asks questions a reader might not have thought
of and answers them with the shortest example found, so surprising
consequences of the rules show up before users find them.

The search, the cards, the findings and the page come from `Tribrach.Cards`.
This file holds only what is the to-do list's own: its actions, how lists
look, its rules, its seeded bugs and its questions.
-/

namespace Todo
namespace Cards

open Tribrach.Cards (FindingKind)

abbrev Rule := Tribrach.Cards.Rule model
abbrev Bug := Tribrach.Cards.Bug model
abbrev Question := Tribrach.Cards.Question model

/-- The item ids the search uses. Three, so that removing one item still
leaves two whose order can be seen. -/
def ids : List Nat := [1, 2, 3]

def allOps : List Op :=
  ids.flatMap (fun i => [Op.add i, Op.complete i, Op.remove i])

/-! ## Plain-English rendering -/

def showItem (it : Item) : String :=
  (if it.done then "[x] " else "[ ] ") ++ toString it.id

def showState (s : List Item) : String :=
  if s.isEmpty then "(empty list)" else "`" ++ ", ".intercalate (s.map showItem) ++ "`"

def showOp : Op → String
  | .add i => s!"`add {i}`"
  | .complete i => s!"`tick {i}`"
  | .remove i => s!"`remove {i}`"

/-! ## Rules -/

def hasId (s : List Item) (i : Nat) : Bool := s.any (fun it => it.id == i)

def isAddOf (present : Bool) (b : List Item) : Op → Bool
  | .add i => hasId b i == present
  | _ => false

def isTickOf (present : Bool) (b : List Item) : Op → Bool
  | .complete i => hasId b i == present
  | _ => false

def isRemove : Op → Bool
  | .remove _ => true
  | _ => false

def addsAtEnd (b : List Item) : Op → List Item → Bool
  | .add i, a => a == b ++ [⟨i, false⟩]
  | _, _ => true

def ticksOnly (b : List Item) : Op → List Item → Bool
  | .complete i, a =>
    a.map (·.id) == b.map (·.id) &&
      (a.zip b).all (fun p => if p.1.id == i then p.1.done else p.1.done == p.2.done)
  | _, _ => true

def removesOnly (b : List Item) : Op → List Item → Bool
  | .remove i, a => a.all (fun it => it.id != i) && a == b.filter (fun it => it.id != i)
  | _, _ => true

def rules : List Rule := [
  { name := "One entry per item"
    plain := "Every item appears on the list at most once."
    applies := fun _ _ => true
    holds := fun _ _ a => uniqueIds a },
  { name := "Adding something already there"
    plain := "Adding an item that is already on the list changes nothing."
    applies := fun b o => isAddOf true b o
    holds := fun b _ a => a == b },
  { name := "Adding something new"
    plain := "Adding a new item puts it at the end of the list, unticked."
    applies := fun b o => isAddOf false b o
    holds := fun b o a => addsAtEnd b o a },
  { name := "Ticking"
    plain := "Ticking an item ticks it and leaves every other item, and the order, as it was."
    applies := fun b o => isTickOf true b o
    holds := fun b o a => ticksOnly b o a },
  { name := "Ticking something that isn't there"
    plain := "Ticking an item that isn't on the list changes nothing."
    applies := fun b o => isTickOf false b o
    holds := fun b _ a => a == b },
  { name := "Removing"
    plain := "Removing an item takes it off the list and leaves everything else as it was."
    applies := fun _ o => isRemove o
    holds := fun b o a => removesOnly b o a }
]

/-! ## Realistic bugs

Forbidden examples come from bugs an app could plausibly have. Each bug is a
small change to the model. A rule earns its place by catching at least one,
and a bug no rule catches is a blind spot worth knowing about.
-/

def bugAddDuplicate : Op → List Item → List Item
  | .add i, s => s ++ [⟨i, false⟩]
  | o, s => step o s

def bugReaddUnticks : Op → List Item → List Item
  | .add i, s => if hasId s i then s.map (fun it => if it.id == i then { it with done := false } else it) else step (.add i) s
  | o, s => step o s

def bugAddAtTop : Op → List Item → List Item
  | .add i, s => if hasId s i then s else ⟨i, false⟩ :: s
  | o, s => step o s

def bugTickToggles : Op → List Item → List Item
  | .complete i, s => s.map (fun it => if it.id == i then { it with done := !it.done } else it)
  | o, s => step o s

def bugTickUnticksOthers : Op → List Item → List Item
  | .complete i, s => s.map (fun it => { it with done := it.id == i })
  | o, s => step o s

def bugTickMissingAdds : Op → List Item → List Item
  | .complete i, s => if hasId s i then step (.complete i) s else s ++ [⟨i, true⟩]
  | o, s => step o s

def bugRemoveUnticksOthers : Op → List Item → List Item
  | .remove i, s => (step (.remove i) s).map (fun it => { it with done := false })
  | o, s => step o s

def bugRemoveLastIgnored : Op → List Item → List Item
  | .remove i, s => if s.length == 1 then s else step (.remove i) s
  | o, s => step o s

def bugRemoveReverses : Op → List Item → List Item
  | .remove i, s => (step (.remove i) s).reverse
  | o, s => step o s

def bugs : List Bug := [
  { name := "adding an item that's already there adds a second copy", step := bugAddDuplicate },
  { name := "adding an item that's already there unticks it", step := bugReaddUnticks },
  { name := "new items go at the top", step := bugAddAtTop },
  { name := "ticking a ticked item unticks it", step := bugTickToggles },
  { name := "ticking one item unticks the others", step := bugTickUnticksOthers },
  { name := "ticking a missing item adds it, ticked", step := bugTickMissingAdds },
  { name := "removing an item unticks the others", step := bugRemoveUnticksOthers },
  { name := "the last item can't be removed", step := bugRemoveLastIgnored },
  { name := "removing an item reverses the rest", step := bugRemoveReverses }
]

/-- Every list of up to three entries with ids 1 to 3, including broken ones
such as duplicates: the outcomes tried when asking "can this rule say no?". -/
def outcomeDomain : List (List Item) :=
  let its := ids.flatMap (fun i => [(⟨i, false⟩ : Item), ⟨i, true⟩])
  let ext := fun (ls : List (List Item)) => ls.flatMap (fun l => its.map (fun it => l ++ [it]))
  let l1 := ext [[]]
  let l2 := ext l1
  [[]] ++ l1 ++ l2 ++ ext l2

/-! ### Fixtures

Rules that exist only to check the findings above. They are not shown on the
page. -/

/-- Rejects a transition (removing must not add a ticked item), but no known
bug does that, so it should report coverage only. -/
def fixtureNoBugCaught : Rule :=
  { name := "fixture: removing never adds a ticked item"
    plain := "Removing an item never adds a ticked item."
    applies := fun _ o => isRemove o
    holds := fun b _ a => a.all (fun it => !it.done || b.contains it) }

/-- Its precondition (a list of four items) can't be reached with three
actions, so it should never apply. -/
def fixtureUnreachable : Rule :=
  { name := "fixture: ticking on a list of four items"
    plain := "Ticking on a list of four items ticks only that item."
    applies := fun b o => b.length == 4 && isTickOf true b o
    holds := fun b o a => ticksOnly b o a }

/-- Accepts everything, so it should never reject. -/
def fixtureAcceptsAll : Rule :=
  { name := "fixture: removing allows anything"
    plain := "Removing an item may produce any list."
    applies := fun _ o => isRemove o
    holds := fun _ _ _ => true }

def fixtures : List (Rule × List FindingKind) := [
  (fixtureNoBugCaught, [.noBugCaught]),
  (fixtureUnreachable, [.neverApplies, .noBugCaught]),
  (fixtureAcceptsAll, [.neverRejects, .noBugCaught])
]

/-! ## Did you know? -/

/-- What a question remembers about the past, kept in a canonical order so
equal memories compare equal. -/
abbrev Memo := List (List Nat)

def ticked (s : List Item) (i : Nat) : Bool := s.any (fun it => it.id == i && it.done)
def unticked (s : List Item) (i : Nat) : Bool := s.any (fun it => it.id == i && !it.done)

def memoKey (l : List Nat) : Nat := l.foldl (fun acc n => acc * 100 + n) 0

/-- Add an entry to a memo, keeping it sorted and free of duplicates. -/
def remember (m : Memo) (x : List Nat) : Memo :=
  if m.contains x then m else (x :: m).mergeSort (fun p q => decide (memoKey p ≤ memoKey q))

/-- A question whose memo is a `Memo`, starting empty. -/
def question (ask : String) (track : Memo → List Item → Op → List Item → Memo)
    (goal : Memo → List Item → Bool) : Question :=
  { ask, Memo := Memo, init := [], same := (· == ·), track, goal }

/-- Remember every item that has ever been ticked. -/
def trackTicked (m : Memo) (_ : List Item) (_ : Op) (after : List Item) : Memo :=
  (after.filter (·.done)).foldl (fun acc it => remember acc [it.id]) m

def goalUnticked (m : Memo) (s : List Item) : Bool :=
  m.any (fun l => l.any (fun i => unticked s i))

/-- Remember the item the last action added, if it was an add. -/
def trackLastAdd (_ : Memo) (_ : List Item) (o : Op) (_ : List Item) : Memo :=
  match o with
  | .add i => [[i]]
  | _ => []

def goalAddedTicked (m : Memo) (s : List Item) : Bool :=
  m.any (fun l => l.any (fun i => ticked s i))

/-- Pairs `[a, b]` where `a` has been seen above `b`. -/
def orderPairs (s : List Item) : List (List Nat) :=
  let idsInOrder := s.map (·.id)
  (List.range idsInOrder.length).flatMap (fun k =>
    (idsInOrder.drop (k + 1)).map (fun b => [idsInOrder.getD k 0, b]))

def trackOrder (m : Memo) (_ : List Item) (_ : Op) (after : List Item) : Memo :=
  (orderPairs after).foldl remember m

def goalSwapped (m : Memo) (s : List Item) : Bool :=
  (orderPairs s).any (fun p => m.contains p.reverse)

/-- Remember whether the last action removed one item and changed another. -/
def trackRemoveSideEffect (_ : Memo) (before : List Item) (o : Op) (after : List Item) : Memo :=
  match o with
  | .remove i => if before.filter (fun it => it.id != i) != after then [[1]] else []
  | _ => []

def goalSideEffect (m : Memo) (_ : List Item) : Bool := !m.isEmpty

def questions : List Question := [
  question "Can a ticked item end up unticked again?" trackTicked goalUnticked,
  question "Can adding an item leave it already ticked?" trackLastAdd goalAddedTicked,
  question "Can two items swap places?" trackOrder goalSwapped,
  question "Can removing one item change another?" trackRemoveSideEffect goalSideEffect
]

/-! ## The page -/

def text : Tribrach.Cards.Text where
  header c := [
    "# Rule cards: to-do example", "",
    "Generated by `lake exe cards --write RULES.md` from `Todo/Model.lean` and",
    "`Todo/Cards.lean`. Don't edit by hand: CI fails if this page is out of date.", "",
    s!"Every example below was found by search. The search tries all {c.states} lists",
    "with items 1, 2 and 3 that can be reached in up to three actions, and every action",
    "on each one. \"Checked\" means true in all of those cases, not proved for every",
    "possible list.", ""]
  scope c := ["## Findings", "",
    s!"Scope: {c.cases} situations (every list reachable in up to three actions, times",
    s!"every action) and {c.outcomes} possible outcomes (every list of up to three entries",
    "with ids 1 to 3, including broken ones such as duplicates). Model violations, rules that",
    "never apply and rules that never say no fail the build. Coverage findings don't: they",
    "describe the list of known bugs, not the rule.", ""]
  start := "an empty list"
  reach := "with items 1, 2 and 3"

def setup : Tribrach.Cards.Setup model where
  ops := allOps
  start := []
  same := (· == ·)
  showState := showState
  showOp := showOp
  outcomes := outcomeDomain
  rules := rules
  bugs := bugs
  questions := questions
  fixtures := fixtures
  text := text

end Cards
end Todo
