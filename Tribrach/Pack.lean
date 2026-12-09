import Tribrach.Cards
import Tribrach.Tickets

/-!
# Spec packs: shared rules a project inherits, sets and overrides

A spec pack (`specpack-*`) holds canonical rules for one domain, such as
HTTP semantics from the RFCs, written once against a small vocabulary model
of its own. A project uses them in four steps:

1. **View.** The project says how its own states and operations look in the
   pack's vocabulary (`View`). `Rule.comap` rewrites a pack rule in the
   project's terms, so it runs unchanged through the project's cards,
   conflict check and spec check.
2. **Parameters.** A pack rule is a Lean function of named parameters, such
   as the retry limit or the status codes that are final. The pack names its
   defaults and may bound each value (`Param.allowed`).
3. **Inherit.** `PackRule.inherit` gives the project's rule, labelled with
   the pack rule's id, and carries the requirements it meets (`Spec.req`),
   so spec drift and the ticket gate cover it like a hand-written rule.
4. **Override on the record.** A project that sets a parameter away from the
   pack's default declares it: `override "http.retry.server-errors"
   "<default stamp>" "<instance stamp>" (ticket := "gh:#12") "why"`.

Every pack rule has a stable id and a stamp of what it means: its id, its
sentence and its parameter values (`PackRule.stamp`). `check` compares the
rules a project inherits with its overrides:

| Code | Finding | Fix |
| --- | --- | --- |
| `TR1101` | a rule is set away from the pack's default with no override | declare the override, with a ticket |
| `TR1102` | the pack's default moved since the override was declared | read the new rule, then re-declare the override against its stamp |
| `TR1103` | the rule changed since the override was declared | re-declare it with a ticket for the new values |
| `TR1104` | an override has no ticket, or one with no tracker scheme | record `ticket := "scheme:id"` |
| `TR1105` | an override names a rule the project doesn't inherit | remove it, or inherit the rule |
| `TR1106` | a parameter is outside what the pack allows | pick an allowed value |
| `TR1107` | two inherited rules share an id | inherit each rule once |

A view that misreads the project's model is caught where it matters: the
pulled-back rule is checked against the project's model by the cards like
any other rule. Proving a view faithful is not required.
-/

open Lean

namespace Tribrach
namespace Pack

open Cards

/-! ## Views and pull-back -/

/-- How a project's states and operations look in a pack's vocabulary. An
operation the vocabulary doesn't name (`op` gives `none`) is outside every
pack rule. -/
structure View (m v : Model) where
  state : m.State → v.State
  op : m.Op → Option v.Op

/-- A pack rule in the project's terms: it applies where the project's
situation, seen through the view, is one the pack rule applies to, and an
outcome follows it when its view does. -/
def _root_.Tribrach.Cards.Rule.comap {m v : Model} (view : View m v) (r : Rule v) : Rule m :=
  { name := r.name, plain := r.plain, contract := r.contract, requirements := r.requirements
    applies := fun b o => match view.op o with
      | some o' => r.applies (view.state b) o'
      | none => false
    holds := fun b o a => match view.op o with
      | some o' => r.holds (view.state b) o' (view.state a)
      | none => true }

/-! ## Pack rules -/

/-- One parameter as set: its name, its value as text (as cards show it),
and whether the pack allows that value. -/
structure Param where
  name : String
  value : String
  allowed : Bool := true
  /-- What the pack allows, in words, for the finding when it doesn't. -/
  bound : String := ""
  deriving Repr, BEq

/-- A pack rule with its parameters set. -/
structure PackRule (v : Model) where
  /-- `pack.area.rule`, such as `http.retry.server-errors`. Never reused
  for another meaning. -/
  id : String
  /-- The pack and its version, such as `specpack-http 0.1`. -/
  pack : String
  /-- Where the rule comes from, such as `RFC 9110 §15.6`. -/
  source : String := ""
  params : List Param := []
  rule : Rule v

/-- The text a pack rule's stamp covers: its id, its sentence and its
parameter values. It moves exactly when what the rule says moves. -/
def PackRule.meaning (p : PackRule v) : String :=
  "\n".intercalate ([p.id, p.rule.plain] ++ p.params.map (fun q => s!"{q.name} = {q.value}"))

def PackRule.stamp (p : PackRule v) : String := Spec.stamp p.meaning

/-- A rule a project inherits: the pack rule as set, the pack's default
for the same id, and the rule in the project's terms. -/
structure Inherited (m : Model) where
  id : String
  pack : String
  source : String
  params : List Param
  /-- The stamp of the rule as the project sets it. -/
  stamp : String
  /-- The stamp of the pack's default for this id. -/
  upstream : String
  rule : Rule m

/-- Inherit `p` through `view`. `default` is the pack's default for the
same rule; the project sets `p` by calling the pack's rule with its own
parameters. -/
def PackRule.inherit {m v : Model} (p : PackRule v) (default : PackRule v) (view : View m v)
    (requirements : List Spec.Ref := []) : Inherited m :=
  let shown := p.params.map (fun q => s!"{q.name} {q.value}")
  let plain := p.rule.plain ++ s!" (From {p.pack}, rule {p.id}" ++
    (if shown.isEmpty then "" else s!"; {", ".intercalate shown}") ++ ".)"
  { id := p.id, pack := p.pack, source := p.source, params := p.params,
    stamp := p.stamp, upstream := default.stamp,
    rule := { p.rule.comap view with name := p.id, plain, requirements } }

/-- A declared difference from the pack's default: the stamp of the
default it was declared against, the stamp of the rule as set, the work
item that asked for it, and why. -/
structure Override where
  id : String
  upstream : String
  stamp : String
  ticket : String := ""
  why : String := ""
  deriving Repr, BEq, Inhabited

/-- `override "http.retry.server-errors" "<default stamp>" "<stamp as set>"
(ticket := "gh:#12") "why"`: the spelling projects use in Lean. -/
def override (id upstream stamp : String) (why : String) (ticket : String := "") : Override :=
  { id, upstream, stamp, ticket, why }

/-! ## The check -/

structure Finding where
  code : String
  id : String
  message : String
  fix : String
  deriving Repr, BEq

def Finding.render (f : Finding) : String :=
  s!"{f.code} {f.id}: {f.message}; Lean: {f.id}; fix: {f.fix}"

/-- Compare inherited rules with their overrides. -/
def check (uses : List (Inherited m)) (overrides : List Override) : List Finding :=
  let dupIds := ((uses.map (·.id)).eraseDups.filter fun i => (uses.filter (·.id == i)).length > 1)
  let dups := dupIds.map fun i =>
    { code := "TR1107", id := i, message := "two inherited rules share this id",
      fix := "inherit each pack rule once; set its parameters in one place" : Finding }
  let perUse := uses.flatMap fun u =>
    let bad := (u.params.filter (!·.allowed)).map fun q =>
      { code := "TR1106", id := u.id, message := s!"{q.name} = {q.value} is outside what {u.pack} allows ({q.bound})",
        fix := s!"pick a value the pack allows for {q.name}" : Finding }
    let ov := match overrides.find? (·.id == u.id) with
      | none =>
        if u.stamp == u.upstream then [] else
          [{ code := "TR1101", id := u.id,
             message := s!"set away from {u.pack}'s default with no override declared",
             fix := s!"declare `override \"{u.id}\" \"{u.upstream}\" \"{u.stamp}\" (ticket := \"…\") \"why\"`, or use the pack's defaults" }]
      | some o =>
        (if o.upstream != u.upstream then
          [{ code := "TR1102", id := u.id,
             message := s!"{u.pack}'s default changed since the override was declared (was {o.upstream}, now {u.upstream})",
             fix := s!"read the pack's new rule; if the override still holds, re-declare it against \"{u.upstream}\"" }] else []) ++
        (if o.stamp != u.stamp then
          [{ code := "TR1103", id := u.id,
             message := s!"the rule as set changed since the override was declared (was {o.stamp}, now {u.stamp})",
             fix := s!"a new value is a spec change: re-declare the override with stamp \"{u.stamp}\" and the ticket that asked for it" }] else []) ++
        (if !Tickets.wellFormed o.ticket then
          [{ code := "TR1104", id := u.id,
             message := if o.ticket.isEmpty then "the override names no ticket" else s!"the override's ticket \"{o.ticket}\" has no tracker scheme",
             fix := "record the work item that asked for it as scheme:id, such as `ticket := \"gh:#12\"`" }] else [])
    bad ++ ov
  let unknown := (overrides.filter fun o => !uses.any (·.id == o.id)).map fun o =>
    { code := "TR1105", id := o.id, message := "an override names a rule the project doesn't inherit",
      fix := "remove the override, or inherit the rule it names" : Finding }
  dups ++ perUse ++ unknown

/-- The rules in the project's terms, for a `Setup`'s rule list. -/
def rules (uses : List (Inherited m)) : List (Rule m) := uses.map (·.rule)

/-- The inherited rules as a page section. -/
def render (uses : List (Inherited m)) (overrides : List Override) : List String :=
  ["## Inherited rules", "", "| Rule | Pack | Source | Set to | Status |", "| --- | --- | --- | --- | --- |"] ++
  uses.map (fun u =>
    let set := if u.params.isEmpty then "defaults" else ", ".intercalate (u.params.map fun q => s!"{q.name} {q.value}")
    let status := match overrides.find? (·.id == u.id) with
      | some o => s!"overridden for {if o.ticket.isEmpty then "no ticket" else o.ticket}: {o.why}"
      | none => if u.stamp == u.upstream then "as the pack says" else "**set away from the default, not declared**"
    s!"| {u.id} | {u.pack} | {u.source} | {set} | {status} |") ++ [""]

/-- Print findings and return the exit code: 1 if any. -/
def report (uses : List (Inherited m)) (overrides : List Override) : IO UInt32 := do
  let fs := check uses overrides
  for f in fs do IO.eprintln f.render
  return if fs.isEmpty then 0 else 1

end Pack
end Tribrach
