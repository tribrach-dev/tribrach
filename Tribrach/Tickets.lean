import Lean.Data.Json
import Tribrach.Spec
import Tribrach.Stratified

/-!
# Tickets: is each spec change one a work item asked for?

Spec changes enter only through a work item: a triaged issue or a new
feature. So whether an edit to a requirement was meant is a lookup, not a
guess. The record is small and lives in the repo, on the rule (or not-a-rule
entry) that states the requirement:

```
req "FR-003" "<new stamp>" (was := "<old stamp>") (ticket := "gh:#123")
```

`ticket` is an opaque id; the build never calls the tracker, so the same
commit always gets the same verdict (offline, on forks, over a replay of
the whole history) and any tracker works.

## Ticket ids: `scheme:id`, for any tracker

A ticket id names its tracker with a scheme, then the tracker's own id:
lowercase letters, digits, `+`, `.` or `-` starting with a letter, a colon,
then the id with no spaces. Core only checks that shape (`wellFormed`) and
compares ids as written, so two entries name the same ticket only when they
spell it the same. It never interprets a scheme: resolving one to a link,
a status or an approver belongs to the host that shows the finding (the
pull request check, a tracker integration). Conventions, none built in:

| Tracker | Id |
| --- | --- |
| GitHub | `gh:#123` (this repository), `gh:owner/repo#123` |
| GitLab | `gl:group/project#123` |
| Jira | `jira:ABC-123` |
| Linear | `linear:ENG-123` |
| Azure Boards | `ado:org/project#123` |
| Anything else | `<scheme>:<id>`, or a link: `https://…` |

An entry whose ticket has no scheme (`#123`, `ABC-123`) authorises nothing
and is reported (`TR0730`), since a bare number can mean a different item
in each tracker. `was` is the stamp of the text
the change replaced: compare-and-swap, with git as the lock. Everything
else is computed: what changed (the base branch's spec against the head's),
and which requirements conflict (the rule conflict check).

The gate is a Datalog program (`Tribrach.Logic`), so every verdict comes
with a why tree, and `Run.check` re-verifies the whole run without the
engine (`Run.check_iff`) before anything is reported.

| Verdict | Means | Fix |
| --- | --- | --- |
| `unauthorised R` | R changed and no entry at its new text names a ticket | revert, or record the ticket |
| `unanchored R` | R was edited for a ticket but no entry says what text it replaced | record `was` |
| `stale R F` | the change replaced text F, but the base no longer has F | rebase and redo the change against the base's text |
| `incomplete T R2` | ticket T changed a requirement that conflicts with R2, and T doesn't cover R2 | carry the change through R2, or record that R2 wins |

A removed requirement shows up in the spec check as an orphan ref; tickets
for removals, and owners (`needs_owner`), come later.
-/

open Lean

namespace Tribrach
namespace Tickets

open Logic

/-! ## Ticket ids -/

private def schemeChar (c : Char) : Bool :=
  (c ≥ 'a' && c ≤ 'z') || (c ≥ '0' && c ≤ '9') || c == '+' || c == '.' || c == '-'

/-- `scheme:id`: a scheme of lowercase letters, digits, `+`, `.` or `-`
starting with a letter, a colon, then a non-empty id with no whitespace or
control characters. The shape of a URI scheme, so a link is one too. -/
def wellFormed (t : String) : Bool :=
  match t.splitOn ":" with
  | scheme :: rest@(_ :: _) =>
    let id := ":".intercalate rest
    match scheme.toList with
    | c :: cs => (c ≥ 'a' && c ≤ 'z') && cs.all schemeChar && !id.isEmpty &&
        id.toList.all (fun c => !c.isWhitespace && c.toNat ≥ 0x20 && c.toNat != 0x7f)
    | [] => false
  | _ => false

/-- The tracker scheme of a well-formed ticket id, such as `gh` or `jira`. -/
def scheme (t : String) : String := (t.splitOn ":").headD ""

#guard wellFormed "gh:#123" && wellFormed "gh:owner/repo#7" && wellFormed "jira:ABC-12" &&
  wellFormed "linear:ENG-4" && wellFormed "ado:org/proj#9" && wellFormed "https://tracker.example/i/5"
#guard !wellFormed "#123" && !wellFormed "ABC-12" && !wellFormed "GH:#1" && !wellFormed "gh:" &&
  !wellFormed ":1" && !wellFormed "gh:# 1" && !wellFormed "1gh:#1" && !wellFormed ""
#guard scheme "jira:ABC-12" == "jira"

/-! ## The facts -/

/-- Every predicate the gate reads or derives, with its arity and what it
says. The rules below are checked against it (`undeclared`), so a
misspelled predicate can't make the gate silently derive nothing. -/
def signature : List (String × Nat × String) :=
  [("changed", 1, "$1 is new or its text changed since the base"),
   ("edited", 1, "$1 was in the base with other text"),
   ("base_stamp", 2, "the base's text of $1 has stamp $2"),
   ("head_stamp", 2, "the head's text of $1 has stamp $2"),
   ("records", 3, "an entry for $1 at stamp $2 names ticket $3"),
   ("replaces", 3, "an entry for $1 at stamp $2 says it replaced stamp $3"),
   ("conflicts", 2, "rules stating $1 and $2 can't both hold"),
   ("authorised", 2, "ticket $2 asked for the current text of $1"),
   ("ticketed", 1, "some ticket asked for the current text of $1"),
   ("replaced", 2, "the current text of $1 replaced stamp $2"),
   ("anchored", 1, "the change to $1 records the text it replaced"),
   ("unauthorised", 1, "$1 changed and no ticket asked for it"),
   ("unanchored", 1, "$1 was edited for a ticket but nothing records the text it replaced"),
   ("stale", 2, "the change to $1 replaced stamp $2, which the base no longer has"),
   ("incomplete", 2, "ticket $1 changed a requirement that conflicts with $2, and doesn't cover $2")]

def templates : Templates := signature.map fun (p, _, s) => (p, s)

private def v (x : String) : Logic.Term := .var x
private def at_ (p : String) (xs : List String) : Atom := ⟨p, xs.map v⟩

/-- The gate. -/
def rules : List Rule :=
  [{ name := "authorised", head := at_ "authorised" ["R", "T"],
     body := [at_ "records" ["R", "S", "T"], at_ "head_stamp" ["R", "S"]] },
   { name := "ticketed", head := at_ "ticketed" ["R"], body := [at_ "authorised" ["R", "T"]] },
   { name := "unauthorised", head := at_ "unauthorised" ["R"],
     body := [at_ "changed" ["R"]], neg := [at_ "ticketed" ["R"]] },
   { name := "replaced", head := at_ "replaced" ["R", "F"],
     body := [at_ "replaces" ["R", "S", "F"], at_ "head_stamp" ["R", "S"]] },
   { name := "anchored", head := at_ "anchored" ["R"], body := [at_ "replaced" ["R", "F"]] },
   { name := "unanchored", head := at_ "unanchored" ["R"],
     body := [at_ "edited" ["R"], at_ "ticketed" ["R"]], neg := [at_ "anchored" ["R"]] },
   { name := "stale", head := at_ "stale" ["R", "F"],
     body := [at_ "changed" ["R"], at_ "replaced" ["R", "F"]], neg := [at_ "base_stamp" ["R", "F"]] },
   { name := "incomplete", head := at_ "incomplete" ["T", "R2"],
     body := [at_ "authorised" ["R", "T"], at_ "conflicts" ["R", "R2"]], neg := [at_ "authorised" ["R2", "T"]] }]

/-- Atoms whose predicate isn't in the signature, or is used with another
arity: `(rule, predicate)`. -/
def undeclared (sig : List (String × Nat × String)) (rs : List Rule) : List (String × String) :=
  rs.flatMap fun r => ((r.head :: r.body ++ r.neg).filter (fun a =>
    !sig.any (fun (p, n, _) => p == a.pred && n == a.args.length))).map (fun a => (r.name, a.pred))

/-- What one requirement did between the base and the head. -/
inductive Change where
  | added
  | edited (was : String)
  deriving Repr, BEq

/-- An entry that states a requirement: a rule's ref, or a not-a-rule entry. -/
structure Entry where
  /-- The rule's name, or `not a rule`. -/
  source : String
  id : String
  stamp : String
  was : String
  ticket : String
  deriving Repr, BEq

def entries (rules : List (String × List Spec.Ref)) (notRules : List Spec.NotRule) : List Entry :=
  rules.flatMap (fun (name, refs) => refs.map fun r =>
    { source := name, id := r.id, stamp := r.stamp, was := r.was, ticket := r.ticket }) ++
  notRules.map fun n => { source := "not a rule", id := n.id, stamp := n.stamp, was := n.was, ticket := n.ticket }

/-- The requirements that are new or changed since the base. -/
def changes (base head : List Spec.Requirement) : List (Spec.Requirement × Change) :=
  head.filterMap fun r =>
    match base.find? (·.id == r.id) with
    | none => some (r, .added)
    | some b => if b.stamp == r.stamp then none else some (r, .edited b.stamp)

/-- The given facts. `conflicts` are pairs of requirement ids whose rules
can't both hold; both directions are added. -/
def facts (base head : List Spec.Requirement) (es : List Entry) (conflicts : List (String × String)) :
    List Fact :=
  let cs := changes base head
  (cs.map fun (r, _) => Fact.mk "changed" [r.id]) ++
  (cs.filterMap fun (r, c) => match c with | .edited _ => some (Fact.mk "edited" [r.id]) | _ => none) ++
  (base.map fun r => Fact.mk "base_stamp" [r.id, r.stamp]) ++
  (head.map fun r => Fact.mk "head_stamp" [r.id, r.stamp]) ++
  ((es.filter (fun e => wellFormed e.ticket)).map fun e => Fact.mk "records" [e.id, e.stamp, e.ticket]) ++
  ((es.filter (!·.was.isEmpty)).map fun e => Fact.mk "replaces" [e.id, e.stamp, e.was]) ++
  ((conflicts.flatMap fun (a, b) => [(a, b), (b, a)]).eraseDups.map fun (a, b) => Fact.mk "conflicts" [a, b])

/-- The requirement-id pairs of a `tribrach.conflicts.v1` file: every
requirement of a conflict's first rule with every one of its second. -/
def conflictPairs (j : Json) : Except String (List (String × String)) := do
  let fmt ← j.getObjValAs? String "format"
  if fmt != "tribrach.conflicts.v1" then throw s!"format is {fmt}"
  let cs ← j.getObjValAs? (Array Json) "conflicts"
  let ids (side : Json) : Except String (List String) := do
    let rs ← side.getObjValAs? (Array Json) "requirements"
    rs.toList.mapM (·.getObjValAs? String "id")
  let pairs ← cs.toList.mapM fun c => do
    let a ← ids (← c.getObjVal? "first")
    let b ← ids (← c.getObjVal? "second")
    pure (a.flatMap fun x => b.map (x, ·))
  return pairs.flatten

/-! ## Verdicts -/

/-- One finding, with its full why tree in plain English. -/
structure Finding where
  code : String
  kind : String
  id : String
  /-- For `stale`: the stamp the change replaced. For `incomplete` and
  `malformed`: the ticket. -/
  detail : String := ""
  why : List String
  deriving Repr

structure Gate where
  changes : List (Spec.Requirement × Change)
  /-- The tickets that authorise each changed requirement. -/
  tickets : List (String × List String)
  findings : List Finding
  /-- The run passed `Run.check`, so every finding (and every absence) follows. -/
  checked : Bool
  deriving Repr

def Gate.ok (g : Gate) : Bool := g.checked && g.findings.isEmpty

def Finding.fix : Finding → String
  | { kind := "unauthorised", id, .. } =>
    s!"no work item asked for this change: revert {id}, or, if a ticket asked for it, record it with `req \"{id}\" \"<stamp>\" (was := \"<old stamp>\") (ticket := \"…\")`"
  | { kind := "unanchored", id, .. } =>
    s!"record the stamp of the text the change replaced: `(was := \"<old stamp>\")` on {id}'s entry"
  | { kind := "stale", id, .. } =>
    s!"the base's text of {id} changed after this change was made: rebase, read the base's text and redo the change, then record its stamp as `was`"
  | { kind := "malformed", id, detail, .. } =>
    s!"\"{detail}\" names no tracker: write it as scheme:id, such as `gh:#123`, `gh:owner/repo#123` or `jira:ABC-12`, on {id}'s entry"
  | { kind := "incomplete", id, detail, .. } =>
    s!"ticket {detail} changed a requirement whose rule conflicts with {id}'s: carry the change through {id} (record `ticket := \"{detail}\"` on its entry), or record which rule wins"
  | _ => ""

/-- Run the gate and check the run. -/
def run (base head : List Spec.Requirement) (es : List Entry) (conflicts : List (String × String)) :
    Except String Gate := do
  let fs := facts base head es conflicts
  let r ← match Logic.run fs rules with
    | .ok r => pure r
    | .error is => throw ("; ".intercalate (is.map (·.render)))
  let why (f : Fact) := match r.why? f with
    | some w => r.explain templates "" w
    | none => []
  let pick (pred code : String) (mk : List String → Option (String × String)) : List Finding :=
    (r.query ⟨pred, [Logic.Term.var "A", .var "B"].take (signature.find? (·.1 == pred) |>.map (·.2.1) |>.getD 1)⟩).filterMap
      fun (_, w) => (mk w.fact.args).map fun (id, detail) =>
        { code, kind := pred, id, detail, why := why w.fact }
  let malformed := (es.filter (fun e => !e.ticket.isEmpty && !wellFormed e.ticket)).map fun e =>
    { code := "TR0730", kind := "malformed", id := e.id, detail := e.ticket,
      why := [s!"- the entry for {e.id} in {e.source} names ticket \"{e.ticket}\", which has no tracker scheme, so it authorises nothing (given)"] : Finding }
  let found := malformed ++
    pick "unauthorised" "TR0724" (fun | [i] => some (i, "") | _ => none) ++
    pick "unanchored" "TR0725" (fun | [i] => some (i, "") | _ => none) ++
    pick "stale" "TR0726" (fun | [i, f] => some (i, f) | _ => none) ++
    pick "incomplete" "TR0727" (fun | [t, i] => some (i, t) | _ => none)
  let cs := changes base head
  let tickets := cs.map fun (q, _) =>
    (q.id, ((r.query ⟨"authorised", [Logic.Term.const q.id, .var "T"]⟩).filterMap fun (s, _) => s.lookup "T").eraseDups)
  return { changes := cs, tickets, findings := found, checked := r.complete && r.check }

/-! ## Output: `tribrach.tickets.v1` -/

def Gate.json (g : Gate) (spec base : String) : Json :=
  Json.mkObj [("format", "tribrach.tickets.v1"), ("spec", Json.str spec), ("base", Json.str base),
    ("ok", Json.bool g.ok), ("checked", Json.bool g.checked),
    ("changes", Json.arr (g.changes.map fun (r, c) =>
      Json.mkObj ([("id", Json.str r.id), ("stamp", Json.str r.stamp),
        ("change", Json.str (match c with | .added => "added" | .edited _ => "edited")),
        ("tickets", Json.arr (((g.tickets.find? (·.1 == r.id)).map (·.2)).getD [] |>.map Json.str).toArray)] ++
        (match c with | .edited w => [("was", Json.str w)] | .added => []))).toArray),
    ("findings", Json.arr (g.findings.map fun f =>
      Json.mkObj ([("code", Json.str f.code), ("kind", Json.str f.kind), ("id", Json.str f.id)] ++
        (if f.kind == "stale" then [("was", Json.str f.detail)] else []) ++
        (if f.kind == "incomplete" || f.kind == "malformed" then [("ticket", Json.str f.detail)] else []) ++
        [("why", Json.arr (f.why.map Json.str).toArray), ("fix", Json.str f.fix)])).toArray)]

/-- The page section for a spec check with a base. -/
def Gate.render (g : Gate) (base : String) : List String :=
  ["## Changes since the base", "",
   s!"Compared with `{base}`. A spec change needs a work item: the entry that states the",
   "requirement at its new text names the ticket, and for an edit, the stamp of the text it replaced.", ""] ++
  (if g.changes.isEmpty then ["No requirement changed.", ""] else
    ["| Requirement | Change | Tickets |", "| --- | --- | --- |"] ++
    g.changes.map (fun (r, c) =>
      let ts := ((g.tickets.find? (·.1 == r.id)).map (·.2)).getD []
      s!"| {r.id} | {match c with | .added => "added" | .edited w => s!"edited (was `{w}`)"} | {if ts.isEmpty then "none" else ", ".intercalate ts} |") ++ [""]) ++
  (if !g.checked then ["**The gate's run didn't pass its check; no verdict.**", ""] else
   if g.findings.isEmpty then (if g.changes.isEmpty then [] else ["Every change is one a ticket asked for, against the base's text, and carried through.", ""]) else
    g.findings.flatMap fun f => [s!"### {f.code} {f.kind}: {f.id}", ""] ++ f.why ++ ["", s!"Fix: {f.fix}", ""])

/-! ## Pinned examples -/

#guard undeclared signature rules == []
#guard undeclared signature [{ name := "typo", head := at_ "unauthorized" ["R"], body := [at_ "changed" ["R"]] }] == [("typo", "unauthorized")]

private def r (id text : String) : Spec.Requirement := ⟨id, text⟩
private def kinds (base head : List Spec.Requirement) (es : List Entry) (cs : List (String × String) := []) : List (String × String) :=
  match run base head es cs with
  | .ok g => if g.checked then g.findings.map (fun f => (f.kind, f.id)) else [("unchecked", "")]
  | .error e => [("error", e)]
private def e (id text : String) (was ticket : String := "") : Entry :=
  { source := "R", id, stamp := Spec.stamp text, was := if was.isEmpty then "" else Spec.stamp was, ticket }

-- nothing changed
#guard kinds [r "FR-1" "a"] [r "FR-1" "a"] [e "FR-1" "a"] == []
-- an edit no ticket asked for
#guard kinds [r "FR-1" "a"] [r "FR-1" "b"] [e "FR-1" "b"] == [("unauthorised", "FR-1")]
-- an edit a ticket asked for, against the base's text
#guard kinds [r "FR-1" "a"] [r "FR-1" "b"] [e "FR-1" "b" "a" "gh:#1"] == []
-- a ticket at an older text doesn't authorise the new one
#guard kinds [r "FR-1" "a"] [r "FR-1" "c"] [e "FR-1" "b" "a" "gh:#1"] == [("unauthorised", "FR-1")]
-- ticketed but nothing says what it replaced
#guard kinds [r "FR-1" "a"] [r "FR-1" "b"] [e "FR-1" "b" "" "gh:#1"] == [("unanchored", "FR-1")]
-- made against text the base no longer has
#guard kinds [r "FR-1" "z"] [r "FR-1" "b"] [e "FR-1" "b" "a" "gh:#1"] == [("stale", "FR-1")]
-- a new requirement needs a ticket, not a `was`
#guard kinds [] [r "FR-2" "n"] [e "FR-2" "n" "" "gh:#2"] == []
#guard kinds [] [r "FR-2" "n"] [] == [("unauthorised", "FR-2")]
-- the ticket changed FR-1, whose rule conflicts with FR-2's, and doesn't cover FR-2
#guard kinds [r "FR-1" "a", r "FR-2" "x"] [r "FR-1" "b", r "FR-2" "x"] [e "FR-1" "b" "a" "gh:#1", e "FR-2" "x"] [("FR-1", "FR-2")] == [("incomplete", "FR-2")]
-- a ticket with no tracker scheme authorises nothing, and says why
#guard kinds [r "FR-1" "a"] [r "FR-1" "b"] [e "FR-1" "b" "a" "#1"] == [("malformed", "FR-1"), ("unauthorised", "FR-1")]
-- any tracker: the gate never interprets the scheme
#guard kinds [r "FR-1" "a"] [r "FR-1" "b"] [e "FR-1" "b" "a" "jira:ABC-12"] == []
-- carried through: FR-2 changed for the same ticket
#guard kinds [r "FR-1" "a", r "FR-2" "x"] [r "FR-1" "b", r "FR-2" "y"] [e "FR-1" "b" "a" "gh:#1", e "FR-2" "y" "x" "gh:#1"] [("FR-1", "FR-2")] == []

end Tickets
end Tribrach
