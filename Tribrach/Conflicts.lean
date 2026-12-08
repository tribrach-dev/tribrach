import Tribrach.Cards

/-!
# Rules that can't both hold

Two business rules can each be reasonable and still contradict each other
in some situation: a refund window says "refund it", a settlement rule says
"never refund after settlement", and a payment that settles inside the
window falls under both. No code can satisfy both, so the conflict is
better found while the rules are still words.

`Setup.conflicts` looks at every situation the cards are checked on (every
reachable state, times every operation). Where two rules both apply, it
asks whether any candidate outcome (the setup's `outcomes` and every
reachable state) satisfies both. When none does, the pair **conflicts**,
with the witness: the shortest way to reach the state, the operation, and
what each rule demands there. A pair is reported once, at its first
witness, shortest first.

The check reads only the rules, the operations and the states they reach;
it doesn't use what the model's step does in the conflicting case. A rule
no outcome satisfies even alone is a different problem (it never says yes)
and isn't reported here.

`conflictMain` gives a command: `[--write PATH | --check PATH | --json]`,
`--expect-conflict` for a rule set kept as a negative example (exits 1 if
it stops conflicting), and exit 1 on any conflict otherwise.
-/

open Lean

namespace Tribrach
namespace Cards

variable {m : Model}

/-- Two rules no outcome satisfies together, and where. -/
structure Conflict (m : Model) where
  first : Rule m
  second : Rule m
  /-- The shortest operations from the start that reach the state. -/
  path : List m.Op
  state : m.State
  op : m.Op

namespace Setup

variable (S : Setup m)

/-- Every outcome the check considers. -/
def candidates : List m.State := S.dedup (S.outcomes ++ S.reachable)

/-- The shortest operations from the start that reach `s`. -/
def pathTo (s : m.State) : List m.Op :=
  ((S.seqs S.depth).find? (fun ops => S.same (m.run ops S.start) s)).getD []

/-- Whether some candidate satisfies rule `r` at `(b, o)`. -/
def satisfiable (r : Rule m) (b : m.State) (o : m.Op) : Bool :=
  S.candidates.any (r.holds b o)

/-- Every pair of rules that can't both hold, each at its first witness. -/
def conflicts : List (Conflict m) :=
  let pairs := (List.range S.rules.length).flatMap fun i =>
    ((List.range S.rules.length).filter (· > i)).map (i, ·)
  pairs.filterMap fun (i, j) => do
    let r1 ← S.rules[i]?
    let r2 ← S.rules[j]?
    let (b, o) ← S.cases.find? fun (b, o) =>
      r1.applies b o && r2.applies b o && S.satisfiable r1 b o && S.satisfiable r2 b o &&
        !S.candidates.any (fun a => r1.holds b o a && r2.holds b o a)
    pure { first := r1, second := r2, path := S.pathTo b, state := b, op := o }

/-- The page: each conflict with its witness, or that none was found. -/
def renderConflicts (title : String) : List String :=
  let cs := S.conflicts
  [s!"# {title}", "",
   "Generated from the rules by `Tribrach.Conflicts`. Don't edit by hand: CI fails if it is out of date.", "",
   s!"Checked every pair of the {S.rules.length} rules in {S.cases.length} situations (every state reachable in up to {S.depth} actions, times every action), against {S.candidates.length} possible outcomes.", ""] ++
  (if cs.isEmpty then ["**No conflict.** Wherever two rules apply together, some outcome satisfies both.", ""]
   else
    [if cs.length == 1 then "**1 conflict.**" else s!"**{cs.length} conflicts.**", ""] ++
    cs.flatMap fun c =>
      let path := if c.path.isEmpty then S.text.start
        else s!"{S.text.start}, then " ++ ", ".intercalate (c.path.map S.showOp)
      [s!"## {c.first.name} vs {c.second.name}", "",
       s!"- **{c.first.name}:** {c.first.plain}",
       s!"- **{c.second.name}:** {c.second.plain}", "",
       s!"**Where they clash:** {path} reaches {S.showState c.state}. Then {S.showOp c.op}: both rules apply, and no outcome satisfies both.", ""])

/-- Where a conflict happens, in words: the path, the state, the operation. -/
def conflictWhere (c : Conflict m) : String :=
  let path := if c.path.isEmpty then S.text.start
    else s!"{S.text.start}, then " ++ ", ".intercalate (c.path.map S.showOp)
  s!"{path} reaches {S.showState c.state}, then {S.showOp c.op}"

def conflictRuleJson (r : Rule m) : Json :=
  Json.mkObj [("name", Json.str r.name), ("plain", Json.str r.plain),
    ("requirements", Json.arr (r.requirements.map fun x =>
      Json.mkObj [("id", Json.str x.id), ("stamp", Json.str x.stamp)]).toArray)]

/-- The conflicts as `tribrach.conflicts.v1` (schema/conflicts.schema.json):
each pair with the requirements its rules record, so a pull request card
can name which requirements can't both hold, and where. -/
def conflictsJson (title : String) : Json :=
  Json.mkObj [("format", "tribrach.conflicts.v1"), ("title", Json.str title),
    ("conflicts", Json.arr (S.conflicts.map fun c => Json.mkObj [
      ("first", conflictRuleJson c.first), ("second", conflictRuleJson c.second),
      ("where", Json.str (S.conflictWhere c)),
      ("state", Json.str (S.showState c.state)), ("op", Json.str (S.showOp c.op))]).toArray)]

def conflictMain (title : String) (args : List String) : IO UInt32 := do
  let expect := args.contains "--expect-conflict"
  let args := args.filter (· != "--expect-conflict")
  let page := "\n".intercalate (S.renderConflicts title)
  let n := S.conflicts.length
  let verdict : IO UInt32 := do
    if expect && n == 0 then
      IO.eprintln "expected a conflict and found none: this rule set is kept as a negative example"
      return 1
    if !expect && n > 0 then
      IO.eprintln s!"{n} conflict(s) between rules"
      return 1
    return 0
  match args with
  | ["--write", p] => IO.FS.writeFile p page; IO.println s!"wrote {p}"; verdict
  | ["--json"] => IO.println (S.conflictsJson title).pretty; verdict
  | ["--check", p] =>
    if (← Spec.readPage p) != page then
      IO.println s!"{p} is out of date"; return 1
    IO.println s!"{p} is up to date"; verdict
  | _ => IO.print page; verdict

end Setup
end Cards
end Tribrach
