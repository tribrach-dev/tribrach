import Lean
import Tribrach.Model
import Tribrach.Contract
import Tribrach.Spec
import Tribrach.Tickets

/-!
# Rule cards

A rule card restates one rule in plain English and shows it at work: a few
situations the rule allows (taken from the model) and, for each seeded bug
the rule catches, what the buggy system would show. Every example is found
by search, not written by hand, so the cards can't drift from the model.

A project supplies only what is its own, as a `Setup`:

- the operations to search, a start state and a depth bound;
- how states and operations look, and the outcomes tried when asking
  whether a rule can say no;
- its rules, seeded bugs, "Did you know?" questions and finding fixtures.

This module does the rest: the search over reachable states, the cards, the
bug-catching examples, the findings and the page (Markdown or JSON).

The search covers every state reachable in up to `depth` operations, and
every operation on each one. That makes the cards *checked*, not *proved*:
they say "true in every case we tried".

Findings keep two kinds apart. A model violation, a rule that never applies
and a rule that never says no are about the rule, and fail the build. A
rule no seeded bug breaks is about the bug list (mutation coverage), and is
only reported.
-/

open Lean

namespace Tribrach
namespace Cards

variable {m : Model}

/-- A rule about one operation: which situations it talks about, and
whether an outcome follows it. -/
structure Rule (m : Model) where
  name : String
  plain : String
  /-- Which situations the rule talks about: the state before and the operation. -/
  applies : m.State → m.Op → Bool
  /-- Whether an outcome follows the rule: before, operation, after. -/
  holds : m.State → m.Op → m.State → Bool
  /-- The contract the rule states, if any. Its evidence claim then
  carries the contract's id, revision and stamp (`Evidence.ofCards`). -/
  contract : Option Contract := none
  /-- The spec requirements the rule states, each with the stamp of the
  text it was written from (`Spec.req "FR-001" "…"`). `--spec` reports a
  requirement whose text has changed since (`Tribrach.Spec`). -/
  requirements : List Spec.Ref := []

/-- A seeded bug: a plausible wrong version of the model's step. -/
structure Bug (m : Model) where
  name : String
  step : m.Op → m.State → m.State

/-- A "Did you know?" question, answered by a tabled search. The memo is what
the question remembers about the past; it must compare equal for equal
pasts, so keep it canonical. -/
structure Question (m : Model) where
  ask : String
  Memo : Type
  init : Memo
  same : Memo → Memo → Bool
  /-- Update the memo after one operation: memo, before, operation, after. -/
  track : Memo → m.State → m.Op → m.State → Memo
  /-- Whether the goal is reached, given the memo and the current state. -/
  goal : Memo → m.State → Bool

inductive FindingKind where
  | modelViolation
  | neverApplies
  | neverRejects
  | noBugCaught
  deriving BEq, Repr

def FindingKind.name : FindingKind → String
  | .modelViolation => "model violation"
  | .neverApplies => "never applies"
  | .neverRejects => "never rejects"
  | .noBugCaught => "no known bug caught"

/-- Whether a finding fails the build. Coverage findings don't. -/
def FindingKind.blocking : FindingKind → Bool
  | .noBugCaught => false
  | _ => true

/-- The sizes of the search, for the page's wording. -/
structure Counts where
  states : Nat
  cases : Nat
  outcomes : Nat
  depth : Nat

/-- The page's wording that depends on the project. Each has a neutral
default. -/
structure Text where
  /-- The lines above the cards. -/
  header : Counts → List String := fun c =>
    ["# Rule cards", "",
     "Generated from the model. Don't edit by hand: CI fails if this page is out of date.", "",
     s!"Every example below was found by search. The search tries all {c.states} states",
     s!"that can be reached in up to {c.depth} actions, and every action on each one.",
     "\"Checked\" means true in all of those cases, not proved for every possible state.", ""]
  /-- The scope paragraph of the findings. -/
  scope : Counts → List String := fun c =>
    ["## Findings", "",
     s!"Scope: {c.cases} situations (every state reachable in up to {c.depth} actions, times",
     s!"every action) and {c.outcomes} possible outcomes. Model violations, rules that",
     "never apply and rules that never say no fail the build. Coverage findings don't: they",
     "describe the list of known bugs, not the rule.", ""]
  /-- How the start state reads in "starting from …". -/
  start : String := "the start state"
  /-- What a complete "no" searched: "all N situations reachable …". -/
  reach : String := "from the start state"

/-- Everything a project supplies. -/
structure Setup (m : Model) where
  ops : List m.Op
  start : m.State
  depth : Nat := 3
  same : m.State → m.State → Bool
  showState : m.State → String
  showOp : m.Op → String
  /-- Outcomes tried when asking whether a rule can say no. Include broken
  states, not only reachable ones. -/
  outcomes : List m.State
  rules : List (Rule m)
  bugs : List (Bug m) := []
  questions : List (Question m) := []
  /-- Rules that exist only to check the findings, with the findings each
  must produce. They are not shown on the page. -/
  fixtures : List (Rule m × List FindingKind) := []
  /-- The most operations a question's search takes before giving up. -/
  searchLimit : Nat := 12
  text : Text := {}
  /-- Spec requirements that are deliberately not rules, with why (a speed
  target, a visual). `--spec` counts them as settled. -/
  notRules : List Spec.NotRule := []

namespace Setup

variable (S : Setup m)

/-- Keep the first of each run of equal states. -/
def dedup (xs : List m.State) : List m.State :=
  (xs.foldl (fun acc x => if acc.any (S.same x) then acc else x :: acc) []).reverse

/-- Every sequence of at most `n` operations, shortest first. -/
def seqs : Nat → List (List m.Op)
  | 0 => [[]]
  | n + 1 =>
    let shorter := seqs n
    shorter ++ (shorter.filter (fun s => s.length == n)).flatMap
      (fun s => S.ops.map (fun o => s ++ [o]))

/-- Every state reachable from the start in up to `depth` operations. -/
def reachable : List m.State :=
  S.dedup ((S.seqs S.depth).map (fun ops => m.run ops S.start))

/-- Every situation the cards are checked on: a state and an operation. -/
def cases : List (m.State × m.Op) :=
  S.reachable.flatMap (fun b => S.ops.map (fun o => (b, o)))

def counts : Counts :=
  { states := S.reachable.length, cases := S.cases.length,
    outcomes := S.outcomes.length, depth := S.depth }

end Setup

/-! ## Cards -/

abbrev Example (m : Model) := m.State × m.Op × m.State

structure Card (m : Model) where
  rule : Rule m
  checked : Nat
  allowed : List (Example m)
  /-- An example per bug the rule catches: what the buggy system would show. -/
  forbidden : List (Example m × String)
  /-- Situations where the model itself breaks the rule. Should be empty. -/
  broken : List (m.State × m.Op)
  /-- An applicable situation and an outcome the rule rejects, built
  independently of the bug list. -/
  rejects : Option (Example m)

/-- Up to three examples spread across the list: first, middle, last. -/
def spread {α : Type} (xs : List α) : List α :=
  if xs.length ≤ 3 then xs
  else [0, xs.length / 2, xs.length - 1].filterMap (fun k => xs[k]?)

namespace Setup

variable (S : Setup m)

/-- The situations a rule applies to. -/
def mine (r : Rule m) : List (m.State × m.Op) :=
  S.cases.filter (fun c => r.applies c.1 c.2)

/-- The first situation where `bug` breaks rule `r`, if any. -/
def caught (r : Rule m) (mine : List (m.State × m.Op)) (bug : Bug m) :
    Option (Example m × String) :=
  (mine.find? (fun c => !(r.holds c.1 c.2 (bug.step c.2 c.1)))).map
    (fun c => ((c.1, c.2, bug.step c.2 c.1), bug.name))

/-- The first applicable situation with an outcome the rule rejects. -/
def rejectWitness (r : Rule m) (mine : List (m.State × m.Op)) : Option (Example m) :=
  mine.findSome? (fun c =>
    (S.outcomes.find? (fun a => !(r.holds c.1 c.2 a))).map (fun a => (c.1, c.2, a)))

/-- A card shows only what the model does where it follows the rule as
allowed, and only bugs caught there as forbidden, so a rule the model
breaks never lists the break itself as an example (`broken` holds those). -/
def card (r : Rule m) : Card m :=
  let mine := S.mine r
  let held := mine.filter (fun c => r.holds c.1 c.2 (m.step c.2 c.1))
  { rule := r, checked := mine.length
    allowed := (spread held).map (fun c => (c.1, c.2, m.step c.2 c.1))
    forbidden := S.bugs.filterMap (caught r held)
    broken := mine.filter (fun c => !(r.holds c.1 c.2 (m.step c.2 c.1)))
    rejects := S.rejectWitness r mine }

/-- Up to three situations where the model breaks the rule, with what it does. -/
def brokenRows (c : Card m) : List (Example m) :=
  (spread c.broken).map (fun x => (x.1, x.2, m.step x.2 x.1))

def cards : List (Card m) := S.rules.map S.card

/-! ## Findings

Four questions about each rule, reported separately:

- **Model violation:** the model itself breaks the rule somewhere in scope.
- **Never applies:** no situation in scope matches the rule's precondition.
- **Never rejects:** the rule accepts every outcome in `outcomes`, in every
  situation it applies to. This is exhaustive over a stated finite domain,
  so it is the only finding that calls a rule vacuous, and only within that
  domain.
- **No known bug caught:** none of the seeded bugs breaks the rule. That is
  a fact about the bug list, not the rule, so it is reported as coverage and
  doesn't fail the build.
-/

end Setup

structure Finding where
  kind : FindingKind
  rule : String
  detail : String

namespace Setup

variable (S : Setup m)

def findingsFor (r : Rule m) : List Finding :=
  let mine := S.mine r
  let broken := mine.filter (fun c => !(r.holds c.1 c.2 (m.step c.2 c.1)))
  let violations : List Finding :=
    if broken.isEmpty then []
    else [{ kind := .modelViolation, rule := r.name,
            detail := s!"the model breaks it in {broken.length} situations" }]
  let vacuity : List Finding :=
    if mine.isEmpty then
      [{ kind := .neverApplies, rule := r.name,
         detail := s!"none of the {S.cases.length} situations in scope matches it" }]
    else
      match S.rejectWitness r mine with
      | some _ => []
      | none =>
        [{ kind := .neverRejects, rule := r.name,
           detail := s!"it accepts all {S.outcomes.length} outcomes in each of the {mine.length} situations it applies to" }]
  let coverage : List Finding :=
    if (S.bugs.filterMap (caught r mine)).isEmpty then
      [{ kind := .noBugCaught, rule := r.name,
         detail := s!"none of the {S.bugs.length} known bugs breaks it" }]
    else []
  violations ++ vacuity ++ coverage

def findings : List Finding := S.rules.flatMap S.findingsFor

def fixtureFailures : List String :=
  S.fixtures.filterMap (fun p =>
    let got := (S.findingsFor p.1).map (·.kind)
    if got == p.2 then none
    else some s!"{p.1.name}: expected {p.2.map FindingKind.name}, got {got.map FindingKind.name}")

/-- Seeded bugs no rule catches anywhere in the search. -/
def blindSpots : List (Bug m) :=
  S.bugs.filter (fun bug => S.rules.all (fun r => (caught r (S.mine r) bug).isNone))

/-- What fails the build: blocking findings, and fixtures whose findings
changed. -/
def problems : List String :=
  (S.findings.filter (·.kind.blocking)).map (fun f => s!"{f.kind.name}: \"{f.rule}\": {f.detail}") ++
    S.fixtureFailures.map (fun msg => s!"fixture check failed: {msg}")

/-! ## Did you know?

Questions are answered by a *tabled* breadth-first search. Instead of trying
every sequence of operations, it walks the distinct situations a sequence
can lead to (the state plus the question's memo), and never visits the same
one twice.

- Level by level, so the first example found is a shortest one.
- If every reachable situation has been visited without reaching the goal,
  the answer is a complete "no", for sequences of any length.
-/

end Setup

structure Found (m : Model) where
  /-- The shortest example, if one was found. -/
  ops : Option (List m.Op)
  /-- How many distinct situations the search visited. -/
  visited : Nat
  /-- True if every reachable situation was visited, so "no" is complete. -/
  exhausted : Bool

namespace Setup

variable (S : Setup m)

/-- Visit the next level, skipping situations already seen. -/
def expand (q : Question m) (seen : List (m.State × q.Memo))
    (frontier : List (m.State × q.Memo × List m.Op)) :
    List (m.State × q.Memo) × List (m.State × q.Memo × List m.Op) :=
  frontier.foldl (fun acc n =>
    S.ops.foldl (fun acc2 o =>
      let after := m.step o n.1
      let mm := q.track n.2.1 n.1 o after
      if acc2.1.any (fun p => S.same p.1 after && q.same p.2 mm) then acc2
      else ((after, mm) :: acc2.1, acc2.2 ++ [(after, mm, n.2.2 ++ [o])])) acc) (seen, [])

def searchFrom (S : Setup m) (q : Question m) : Nat → List (m.State × q.Memo) →
    List (m.State × q.Memo × List m.Op) → Found m
  | 0, seen, frontier =>
    match frontier.find? (fun n => q.goal n.2.1 n.1) with
    | some n => { ops := some n.2.2, visited := seen.length, exhausted := false }
    | none => { ops := none, visited := seen.length, exhausted := frontier.isEmpty }
  | k + 1, seen, frontier =>
    match frontier.find? (fun n => q.goal n.2.1 n.1) with
    | some n => { ops := some n.2.2, visited := seen.length, exhausted := false }
    | none =>
      let r := S.expand q seen frontier
      if r.2.isEmpty then { ops := none, visited := r.1.length, exhausted := true }
      else S.searchFrom q k r.1 r.2

def search (q : Question m) : Found m :=
  S.searchFrom q S.searchLimit [(S.start, q.init)] [(S.start, q.init, [])]

/-- How many sequences of up to `n` operations exist, for comparison. -/
def sequencesUpTo (n : Nat) : Nat :=
  (List.range (n + 1)).foldl (fun acc k => acc + S.ops.length ^ k) 0

/-! ## The page -/

def row (ex : Example m) : String :=
  s!"| {S.showState ex.1} | {S.showOp ex.2.1} | {S.showState ex.2.2} |"

def statesLine (r : Rule m) : List String :=
  if r.requirements.isEmpty then [] else
    [s!"States {", ".intercalate (r.requirements.map (·.id))} in the spec.", ""]

/-- Where the model breaks the rule: a heading line and a table, or nothing. -/
def brokenLines (c : Card m) : List String :=
  if c.broken.isEmpty then [] else
    [s!"**The model breaks this rule** in {c.broken.length} of the {c.checked} situations it applies to, for example:", "",
     "| Before | Action | The model gives |", "| --- | --- | --- |"] ++
    (brokenRows c).map S.row ++ [""]

def renderCard (n : Nat) (c : Card m) : List String :=
  [s!"## {n}. {c.rule.name}", "", c.rule.plain, ""] ++ statesLine c.rule ++
  (if c.broken.isEmpty then
    [s!"Checked on {c.checked} situations; the model follows the rule in every one.", ""]
  else S.brokenLines c) ++ [
   (match c.rejects with
    | some ex => s!"It can say no: {S.showState ex.1} then {S.showOp ex.2.1} must not give {S.showState ex.2.2}."
    | none => "It never says no to any outcome tried."),
   s!"It catches {c.forbidden.length} of the {S.bugs.length} known bugs.", "",
   (if c.broken.isEmpty then "**Allowed.** What the model does:" else "**Allowed.** What the model does where it follows the rule:"), "",
   "| Before | Action | After |", "| --- | --- | --- |"] ++
  c.allowed.map S.row ++
  ["", "**Forbidden.** Bugs this rule catches, and what the buggy app would show:", "",
   "| Bug | Before | Action | Buggy app shows |", "| --- | --- | --- | --- |"] ++
  c.forbidden.map (fun f =>
    s!"| {f.2} | {S.showState f.1.1} | {S.showOp f.1.2.1} | {S.showState f.1.2.2} |") ++ [""]

def renderBlindSpots : List String :=
  ["## Bugs these rules would miss", "",
   s!"The search tried {S.bugs.length} realistic bugs against every rule.", ""] ++
  (if S.blindSpots.isEmpty then
    ["Every one is caught by at least one rule.", ""]
  else
    ["These ones slip past every rule, so a buggy app would still pass:", ""] ++
    S.blindSpots.map (fun b => s!"- {b.name}") ++ [""])

def renderFindings : List String :=
  S.text.scope S.counts ++
  (let cov := S.findings.filter (fun f => !f.kind.blocking)
   if cov.isEmpty then ["None: every rule applies, can say no, and catches at least one known bug.", ""]
   else cov.map (fun f => s!"- {f.kind.name}: \"{f.rule}\": {f.detail}") ++ [""])

def renderTrace (ops : List m.Op) : List String :=
  ((List.range ops.length).zip ops).map (fun (k, o) =>
    s!"{k + 1}. {S.showOp o} gives {S.showState (m.run (ops.take (k + 1)) S.start)}")

def renderQuestion (q : Question m) : List String :=
  let r := S.search q
  match r.ops with
  | some ops =>
    [s!"### {q.ask}", "", s!"**Yes.** The shortest way, starting from {S.text.start}:", ""] ++
    S.renderTrace ops ++
    ["", s!"Found after visiting {r.visited} distinct situations; trying every sequence of up to {ops.length} actions would mean {S.sequencesUpTo ops.length}.",
     "", "If this isn't what users should see, it's a rule to change, not a bug in the app.", ""]
  | none =>
    if r.exhausted then
      [s!"### {q.ask}", "",
       s!"**No**, never, in any number of actions: the search visited all {r.visited} situations reachable {S.text.reach}.", ""]
    else
      [s!"### {q.ask}", "",
       s!"**No** within {S.searchLimit} actions (the search stopped there, so this is not a complete answer).", ""]

/-- The whole page as Markdown. -/
def render : String :=
  let body := ((List.range S.cards.length).zip S.cards).flatMap (fun p => S.renderCard (p.1 + 1) p.2)
  let dyk := if S.questions.isEmpty then [] else
    ["## Did you know?", "",
     "Questions about the rules, answered with the shortest example a tabled search",
     "finds. The search never visits the same situation twice, so a \"no\" can cover",
     "sequences of any length.", ""] ++
    S.questions.flatMap S.renderQuestion
  "\n".intercalate (S.text.header S.counts ++ body ++ S.renderBlindSpots ++ S.renderFindings ++ dyk)

def exampleJson (ex : Example m) : Json :=
  Json.mkObj [("before", S.showState ex.1), ("op", S.showOp ex.2.1), ("after", S.showState ex.2.2)]

/-- The cards and findings as JSON (`tribrach.cards.v1`), with states and
operations as the project shows them. -/
def json : Json :=
  Json.mkObj [
    ("format", "tribrach.cards.v1"),
    ("states", S.reachable.length), ("situations", S.cases.length),
    ("outcomes", S.outcomes.length), ("depth", S.depth),
    ("cards", Json.arr (S.cards.map (fun c => Json.mkObj (([
      ("rule", c.rule.name), ("plain", c.rule.plain), ("checked", c.checked)] : List (String × Json)) ++
      (if c.rule.requirements.isEmpty then [] else
        [("requirements", Json.arr (c.rule.requirements.map (fun x =>
          Json.mkObj [("id", Json.str x.id), ("stamp", Json.str x.stamp)])).toArray)]) ++ ([
      ("allowed", Json.arr (c.allowed.map S.exampleJson).toArray),
      ("forbidden", Json.arr (c.forbidden.map (fun f =>
        Json.mkObj [("bug", f.2), ("example", S.exampleJson f.1)])).toArray),
      ("rejects", match c.rejects with | some ex => S.exampleJson ex | none => Json.null)] : List (String × Json)) ++
      (if c.broken.isEmpty then [] else
        [("broken", Json.mkObj [("count", c.broken.length),
          ("examples", Json.arr ((brokenRows c).map S.exampleJson).toArray)])])))).toArray),
    ("blindSpots", Json.arr (S.blindSpots.map (fun b => (b.name : Json))).toArray),
    ("findings", Json.arr (S.findings.map (fun f => Json.mkObj [
      ("kind", f.kind.name), ("rule", f.rule), ("detail", f.detail),
      ("blocking", f.kind.blocking)])).toArray),
    ("questions", Json.arr (S.questions.map (fun q =>
      let r := S.search q
      Json.mkObj [("ask", q.ask),
        ("answer", match r.ops with
          | some _ => "yes" | none => if r.exhausted then "no" else "unknown"),
        ("ops", match r.ops with
          | some ops => Json.arr (ops.map (fun o => (S.showOp o : Json))).toArray
          | none => Json.null),
        ("visited", r.visited)])).toArray)]

end Setup

/-! ## Review

A rule card is what a reviewer approves: the rule's sentence and the
examples the search found. They approve or ask for new wording without
reading Lean. Reviews live in a file (`tribrach.rule-reviews.v1`), and each
names the card's **stamp**, a hash of what the reviewer saw: the sentence
and every example. When the model or the rule changes what the card shows,
the stamp changes and the approval goes stale, so it has to be looked at
again. -/

/-- What a reviewer decided about one card. -/
inductive ReviewVerdict where
  | approved
  /-- New wording proposed: the rule (and its Lean definition) should change. -/
  | edit
  deriving DecidableEq, Repr

structure RuleReview where
  rule : String
  stamp : String
  by_ : String
  verdict : ReviewVerdict
  /-- For an edit: the sentence the reviewer wants. -/
  proposed : Option String := none
  note : Option String := none

/-- A card's status against the reviews. -/
inductive ReviewStatus where
  | approved (by_ : String)
  /-- Approved, but the card has changed since. -/
  | stale (by_ : String)
  | editRequested (by_ : String) (proposed : String)
  | unreviewed

def ReviewStatus.fields : ReviewStatus → List (String × Json)
  | .approved b => [("by", Json.str b)]
  | .stale b => [("by", Json.str b)]
  | .editRequested b p => [("by", Json.str b), ("proposed", Json.str p)]
  | .unreviewed => []

def ReviewStatus.name : ReviewStatus → String
  | .approved _ => "approved" | .stale _ => "stale" | .editRequested _ _ => "edit-requested" | .unreviewed => "unreviewed"

/-- 16 hex digits. -/
def hex16 (n : UInt64) : String :=
  let digits := (List.range 16).map fun i => ((n >>> (4 * (15 - i).toUInt64)) &&& 15).toNat
  String.ofList (digits.map fun d => "0123456789abcdef".toList[d]!)

def readReviews (j : Json) : Except String (List RuleReview) := do
  let fmt ← j.getObjValAs? String "format"
  if fmt != "tribrach.rule-reviews.v1" then throw s!"format {fmt}, want tribrach.rule-reviews.v1"
  let rs ← j.getObjValAs? (Array Json) "reviews"
  rs.toList.mapM fun r => do
    let v ← r.getObjValAs? String "verdict"
    let verdict ← match v with
      | "approved" => pure ReviewVerdict.approved
      | "edit" => pure .edit
      | other => throw s!"verdict {other}, want approved or edit"
    let proposed := (r.getObjValAs? String "proposed").toOption
    if verdict == .edit && proposed.isNone then throw "an edit review needs proposed wording"
    return { rule := ← r.getObjValAs? String "rule", stamp := ← r.getObjValAs? String "stamp"
             by_ := ← r.getObjValAs? String "by", verdict, proposed
             note := (r.getObjValAs? String "note").toOption }

namespace Setup

variable (S : Setup m)

/-- What the reviewer sees on a card, as one string: the sentence and every
example, as the project shows them. -/
def cardText (c : Card m) : String :=
  let ex (e : Example m) := s!"{S.showState e.1} | {S.showOp e.2.1} | {S.showState e.2.2}"
  "\n".intercalate ([c.rule.name, c.rule.plain] ++ c.allowed.map ex ++ c.forbidden.map (fun f => s!"{f.2}: {ex f.1}"))

def stamp (c : Card m) : String := hex16 (hash (S.cardText c))

/-- A card's status: the last review of this rule decides. An approval of
another stamp is stale; an edit of another stamp no longer applies. -/
def statusOf (reviews : List RuleReview) (c : Card m) : ReviewStatus :=
  match (reviews.filter (·.rule == c.rule.name)).getLast? with
  | none => .unreviewed
  | some r =>
    if r.stamp != S.stamp c then
      if r.verdict == .approved then .stale r.by_ else .unreviewed
    else match r.verdict with
      | .approved => .approved r.by_
      | .edit => .editRequested r.by_ (r.proposed.getD "")

/-- The review page: every card with its status, sentence, examples and
stamp, and how to approve or propose new wording. -/
def renderReview (reviews : List RuleReview) : String :=
  let cards := S.cards
  let count (p : ReviewStatus → Bool) := (cards.filter (fun c => p (S.statusOf reviews c))).length
  let body := ((List.range cards.length).zip cards).flatMap fun (i, c) =>
    let st := S.statusOf reviews c
    let line := match st with
      | .approved b => s!"**Approved** by {b}."
      | .stale b => s!"**Needs a new look.** {b} approved an earlier version; the examples or wording have changed since."
      | .editRequested b p => s!"**New wording requested** by {b}. The rule has to change before this card can be approved:\n\n> {p}"
      | .unreviewed => "**Not reviewed yet.**"
    [s!"## {i + 1}. {c.rule.name}", "", s!"> {c.rule.plain}", "", line, ""] ++ S.brokenLines c ++
    ["What it allows:", "", "| Before | Action | After |", "| --- | --- | --- |"] ++
    c.allowed.map S.row ++
    (if c.forbidden.isEmpty then [""] else
      ["", "What it stops:", "", "| Mistake | Before | Action | Would show |", "| --- | --- | --- | --- |"] ++
      c.forbidden.map (fun f => s!"| {f.2} | {S.showState f.1.1} | {S.showOp f.1.2.1} | {S.showState f.1.2.2} |") ++ [""]) ++
    [s!"Stamp: `{S.stamp c}`", ""]
  "\n".intercalate ([
    "# Rule review", "",
    "Generated from the model. Each rule is one sentence and the examples a search found for it.",
    "Approve a rule if the sentence and the examples say what the product should do; otherwise",
    "propose the wording you want. Nothing here needs Lean.", "",
    s!"{count (· matches ReviewStatus.approved _)} approved, {count (· matches ReviewStatus.stale _)} need a new look, " ++
      s!"{count (· matches ReviewStatus.editRequested _ _)} with new wording requested, {count (· matches ReviewStatus.unreviewed)} not reviewed.", "",
    "To record a review, add an entry to the reviews file (`tribrach.rule-reviews.v1`) with the rule,",
    "the stamp shown under it, your name and `\"verdict\": \"approved\"`, or `\"verdict\": \"edit\"` with",
    "`\"proposed\"`: the sentence you want. A stamp changes whenever the rule's examples or wording do,",
    "so an approval always covers exactly what you saw.", ""] ++ body)

def reviewCardJson (reviews : List RuleReview) (c : Card m) : Json :=
  let st := S.statusOf reviews c
  Json.mkObj ([("rule", Json.str c.rule.name), ("plain", Json.str c.rule.plain), ("stamp", Json.str (S.stamp c)),
    ("status", Json.str st.name)] ++ st.fields)

def reviewJson (reviews : List RuleReview) : Json :=
  Json.mkObj [("format", "tribrach.rule-review.v1"),
    ("cards", Json.arr (S.cards.map (S.reviewCardJson reviews)).toArray)]

/-- `--review REVIEWS.json [--write PATH | --check PATH | --json] [--require-approved]`:
the review page against a reviews file (a missing file means no reviews).
`--require-approved` exits 1 unless every card is approved at its current
stamp, so CI can hold a change until its rules are signed off. -/
def reviewMain (args : List String) : IO UInt32 := do
  let requireAll := args.contains "--require-approved"
  let args := args.filter (· != "--require-approved")
  let some path := args.head? | IO.eprintln "usage: cards --review REVIEWS.json [--write PATH | --check PATH | --json] [--require-approved]"; return 2
  let reviews ← if ← System.FilePath.pathExists path then
      match Json.parse (← IO.FS.readFile path) >>= readReviews with
      | .ok rs => pure rs
      | .error e => IO.eprintln s!"TR0701 {path} isn't a tribrach.rule-reviews.v1 file: {e}; Lean: Tribrach.Cards.readReviews; fix: see schema/rule-reviews.schema.json"; return 2
    else pure []
  let unknown := reviews.filter (fun r => !S.rules.any (·.name == r.rule))
  for r in unknown do IO.eprintln s!"warning: {path} reviews \"{r.rule}\", which isn't a rule"
  let text := S.renderReview reviews
  let code ← match args.tail with
    | ["--write", out] => IO.FS.writeFile out text; IO.println s!"wrote {out}"; pure 0
    | ["--check", out] =>
      if (← Spec.readPage out) == text then IO.println s!"{out} is up to date"; pure 0
      else IO.println s!"{out} is out of date; run `lake exe cards --review {path} --write {out}`"; pure 1
    | ["--json"] => IO.println (S.reviewJson reviews).pretty; pure 0
    | _ => IO.print text; pure 0
  if code != 0 then return code
  if requireAll then
    let open_ := S.cards.filter (fun c => !(S.statusOf reviews c matches ReviewStatus.approved _))
    if !open_.isEmpty then
      IO.eprintln s!"{open_.length} rule(s) not approved at their current stamp: {", ".intercalate (open_.map (·.rule.name))}"
      return 1
  return 0

/-! ## Specs

`--spec SPEC.md` reads a spec's requirements (`Tribrach.Spec`) and shows,
for each one, the rules that state it, its status and, for a rule, its card
examples and review status. A requirement edited since its rule was written
is **drifted**; one no rule states (and not declared a non-rule) is
**uncovered**; one still holding an open question is **unclear**. -/

def specRules : List (String × List Spec.Ref) := S.rules.map fun r => (r.name, r.requirements)

/-- Open cases: situations the search reached that no rule applies to,
with what the model does there. The spec doesn't say what should happen,
so each is a question for its author. -/
def unsaid : List (Example m) :=
  (S.cases.filter (fun c => !S.rules.any (fun r => r.applies c.1 c.2))).map
    (fun c => (c.1, c.2, m.step c.2 c.1))

def specCheck (md : String) : Spec.Check := Spec.check (Spec.read md) S.specRules S.notRules

def statusText : Spec.Status → String
  | .current => "a rule states it, written from this text"
  | .drifted _ => "**changed since its rule was written**"
  | .uncovered => "**no rule states it**"
  | .unclear => "**still has an open question**"
  | .notRule why => s!"not a rule: {why}"
  | .notRuleChanged why _ => s!"**declared not a rule ({why}), and changed since**"

def renderSpec (path : String) (c : Spec.Check) (reviews : Option (List RuleReview)) : String :=
  let count (p : Spec.Status → Bool) := (c.lines.filter (fun l => p l.status)).length
  let ruleLines (l : Spec.Line) : List String := l.rules.flatMap fun name =>
    match S.cards.find? (·.rule.name == name) with
    | none => []
    | some card =>
      let review := match reviews with
        | none => ""
        | some rs => match S.statusOf rs card with
          | .approved b => s!" Approved by {b}."
          | .stale b => s!" {b} approved an earlier version; needs a new look."
          | .editRequested b _ => s!" {b} asked for new wording."
          | .unreviewed => " Not reviewed yet."
      let stale := card.rule.requirements.filter (fun x => x.id == l.req.id && x.stamp != l.req.stamp)
      let written := match stale.head? with
        | some x => s!" Written from stamp `{x.stamp}`."
        | none => ""
      [s!"Rule **{name}**: {card.rule.plain}{review}{written}", ""] ++ S.brokenLines card ++
      (if card.allowed.isEmpty then [] else
        (if card.broken.isEmpty then [] else ["Where it holds:", ""]) ++
        ["| Before | Action | After |", "| --- | --- | --- |"] ++ card.allowed.map S.row ++ [""])
  let body := c.lines.flatMap fun l =>
    [s!"## {l.req.id}", "", s!"> {l.req.text}", "", s!"Status: {statusText l.status}. Stamp `{l.req.stamp}`.", ""] ++
    (let fix := l.status.fix l.req.id l.req.stamp; if fix.isEmpty then [] else [fix, ""]) ++
    ruleLines l
  let orphans := if c.orphans.isEmpty then [] else
    ["## Rules for requirements the spec no longer has", ""] ++
    c.orphans.map (fun o => s!"- **{o.rule}** states {o.id}. Remove the ref, or the rule, or put the requirement back.") ++ [""]
  let dups := if c.duplicates.isEmpty then [] else
    ["## Ids used twice", "", s!"{", ".intercalate c.duplicates}: give each requirement its own id.", ""]
  let open_ := S.unsaid
  let opens := ["## What the spec doesn't say", ""] ++
    (if open_.isEmpty then [s!"Every situation the search reached ({S.cases.length}) falls under a rule.", ""] else
      [s!"{open_.length} of the {S.cases.length} situations the search reached fall under no rule. For each, either a",
       "requirement should say what happens, or the model's choice is fine and can stay unstated.", "",
       "| Before | Action | The model does |", "| --- | --- | --- |"] ++
      (open_.take 10).map S.row ++
      (if open_.length > 10 then ["", s!"and {open_.length - 10} more (`--json` lists them all)."] else []) ++ [""])
  "\n".intercalate ([
    "# Spec check", "",
    s!"Each requirement in `{path}` with the rules that state it. A rule records the stamp of the",
    "text it was written from, so editing a requirement shows here until its rule is read again.", "",
    s!"{c.lines.length} requirements: {count (· == .current)} current, {count (fun s => s matches .drifted _ || s matches .notRuleChanged _ _)} changed since their rule, " ++
      s!"{count (· == .uncovered)} with no rule, {count (· == .unclear)} with an open question, {count (· matches .notRule _)} declared not a rule.", ""] ++
    body ++ orphans ++ dups ++ opens)

/-- The ticket gate (`Tribrach.Tickets`) for this spec against its base,
given pairs of requirement ids whose rules can't both hold. -/
def ticketGate (base md : String) (conflicts : List (String × String)) : Except String Tickets.Gate :=
  Tickets.run (Spec.read base) (Spec.read md) (Tickets.entries S.specRules S.notRules) conflicts

/-- `--spec SPEC.md [--review REVIEWS.json] [--base BASE.md [--conflicts CONFLICTS.json]] [--write PATH | --check PATH | --json] [--require-current] [--require-ticket]`.
`--require-current` exits 1 unless every requirement is current or declared
not a rule, no rule states a requirement the spec lacks and no id is used
twice. `--base BASE.md` is the same spec on the base branch (`git show
BASE:SPEC.md`; a missing file reads as an empty spec): the page gains a
"Changes since the base" section and `--json` a `tickets` object
(`tribrach.tickets.v1`). `--conflicts` is the output of `cards conflicts
--json` (`tribrach.conflicts.v1`), so a ticket that changed one side of a
conflict must carry it through the other. `--require-ticket` exits 1 unless
every change is one a work item asked for (`Tribrach.Tickets`). -/
def specMain (args : List String) : IO UInt32 := do
  let requireCurrent := args.contains "--require-current"
  let requireTicket := args.contains "--require-ticket"
  let args := args.filter (fun a => a != "--require-current" && a != "--require-ticket")
  let usage := "usage: cards --spec SPEC.md [--review REVIEWS.json] [--base BASE.md [--conflicts CONFLICTS.json]] [--write PATH | --check PATH | --json] [--require-current] [--require-ticket]"
  let some path := args.head? | IO.eprintln usage; return 2
  let (reviewPath, rest) := match args.tail with
    | "--review" :: r :: rest => (some r, rest)
    | rest => (none, rest)
  let (basePath, rest) := match rest with
    | "--base" :: b :: rest => (some b, rest)
    | rest => (none, rest)
  let (conflictsPath, rest) := match rest with
    | "--conflicts" :: f :: rest => (some f, rest)
    | rest => (none, rest)
  let conflicts ← match conflictsPath with
    | none => pure []
    | some f =>
      match Json.parse (← IO.FS.readFile f) >>= Tickets.conflictPairs with
      | .ok ps => pure ps
      | .error e => IO.eprintln s!"TR0728 {f} isn't a tribrach.conflicts.v1 file: {e}; Lean: Tribrach.Tickets.conflictPairs; fix: pass the output of `lake exe cards conflicts --json`"; return 2
  if requireTicket && basePath.isNone then
    IO.eprintln "TR0728 --require-ticket needs --base BASE.md; Lean: Tribrach.Tickets.run; fix: pass the spec as it is on the base branch (`git show BASE:SPEC.md > base.md`)"; return 2
  let md ← try IO.FS.readFile path catch e =>
    IO.eprintln s!"TR0720 can't read the spec {path}: {e}; Lean: Tribrach.Spec.read; fix: pass the feature's spec.md"; return 2
  let reviews ← match reviewPath with
    | none => pure none
    | some rp =>
      if ← System.FilePath.pathExists rp then
        match Json.parse (← IO.FS.readFile rp) >>= readReviews with
        | .ok rs => pure (some rs)
        | .error e => IO.eprintln s!"TR0701 {rp} isn't a tribrach.rule-reviews.v1 file: {e}; Lean: Tribrach.Cards.readReviews; fix: see schema/rule-reviews.schema.json"; return 2
      else pure (some [])
  let c := S.specCheck md
  let gate ← match basePath with
    | none => pure none
    | some bp =>
      let base ← if ← System.FilePath.pathExists bp then
          match ← (IO.FS.readFile bp).toBaseIO with
          | .ok t => pure t
          | .error e =>
            IO.eprintln s!"TR0728 can't read the base spec {bp}: {e}; Lean: Tribrach.Tickets.run; fix: pass the spec as it is on the base branch"; return 2
        else pure ""
      match S.ticketGate base md conflicts with
      | .ok g => pure (some (bp, g))
      | .error e => IO.eprintln s!"TR0729 the ticket gate didn't run: {e}; Lean: Tribrach.Tickets.rules; fix: report it, this is a bug in core"; return 2
  let text := S.renderSpec path c reviews
  let text := match gate with
    | some (bp, g) => text ++ "\n" ++ "\n".intercalate (g.render bp)
    | none => text
  let code ← match rest with
    | ["--write", out] => IO.FS.writeFile out text; IO.println s!"wrote {out}"; pure 0
    | ["--check", out] =>
      if (← Spec.readPage out) == text then IO.println s!"{out} is up to date"; pure 0
      else IO.println s!"{out} is out of date; run `lake exe cards --spec {path} --write {out}`"; pure 1
    | ["--json"] =>
      let j := (c.json path).setObjVal! "open" (Json.arr (S.unsaid.map S.exampleJson).toArray)
      let j := match gate with
        | some (bp, g) => j.setObjVal! "tickets" (g.json path bp)
        | none => j
      IO.println j.pretty; pure 0
    | [] => IO.print text; pure 0
    | _ => IO.eprintln usage; pure 2
  if code != 0 then return code
  if requireCurrent && !c.ok then
    for l in c.lines.filter (!·.status.ok) do
      IO.eprintln s!"TR0721 {l.req.id} is {l.status.name}; Lean: {", ".intercalate (if l.rules.isEmpty then ["no rule"] else l.rules)}; fix: {l.status.fix l.req.id l.req.stamp}"
    for o in c.orphans do
      IO.eprintln s!"TR0722 rule \"{o.rule}\" states {o.id}, which {path} doesn't have; fix: remove the ref or put the requirement back"
    for d in c.duplicates do
      IO.eprintln s!"TR0723 {d} is used twice in {path}; fix: give each requirement its own id"
    return 1
  if requireTicket then
    if let some (_, g) := gate then
      if !g.checked then
        IO.eprintln "TR0729 the ticket gate's run didn't pass Run.check; Lean: Tribrach.Logic.Run.check; fix: report it, this is a bug in core"; return 1
      for f in g.findings do
        let rulesFor := (S.specRules.filter (fun (_, refs) => refs.any (·.id == f.id))).map (·.1)
        IO.eprintln s!"{f.code} {f.id} {f.kind}; Lean: {", ".intercalate (if rulesFor.isEmpty then ["Tribrach.Tickets.rules"] else rulesFor)}; fix: {f.fix}"
      if !g.findings.isEmpty then return 1
  return 0

end Setup

namespace Setup

variable (S : Setup m)

/-- A command line for a project's cards:

- no arguments prints the page;
- `--write PATH` writes it;
- `--check PATH` fails if the file is out of date;
- `--json` prints the JSON instead;
- `--review REVIEWS.json …` is the review page (`reviewMain`);
- `--spec SPEC.md …` is the spec check (`specMain`).

Every mode fails if the model breaks a rule, a rule is vacuous, or a
fixture's findings changed. The modes that only print (no `--write` or
`--check`) still print first, so a failing check still shows its cards and
a pull request whose rules a person must choose between (the model can't
follow both) still gets its "Which wins?" card. -/
def main (args : List String) : IO UInt32 := do
  let problems := S.problems
  let text := S.render
  if !problems.isEmpty then
    for p in problems do
      IO.eprintln s!"problem: {p}"
    if !(args.contains "--write" || args.contains "--check") then
      match args with
      | "--review" :: rest => discard <| S.reviewMain rest
      | "--spec" :: rest => discard <| S.specMain rest
      | ["--json"] => IO.println S.json.pretty
      | [] => IO.print text
      | _ => pure ()
    return 1
  match args with
  | "--review" :: rest => S.reviewMain rest
  | "--spec" :: rest => S.specMain rest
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
    IO.println S.json.pretty
    return 0
  | _ =>
    IO.print text
    return 0

end Setup
end Cards
end Tribrach
