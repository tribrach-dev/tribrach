import Tribrach.Triage
import Tribrach.Evidence

/-!
# Triage, run at once

A one-at-a-time replay can't explain a report whose operations raced: two
transfers a few milliseconds apart replay one after the other and come out
fine, so the report is "cannot reproduce". When the model has ways of
running (`Cards.Concurrency`), triage takes a second look: it searches
every interleaving of the report's operations, from the report's start
state, on each way of running. The report **reproduces when run at once**
when an interleaving

* ends in exactly the state the user saw, or
* breaks a rule that the user's state breaks too.

The result is a code bug, with the shortest interleaving as evidence, the
racing way's fix, and a `reproduces-at-once` confidence signal. Only
reports that replay as "cannot reproduce", "code bug" or "race not
modelled" get the second look; it needs two or more operations, all in the
model. A report of overlapping calls that no way of running reproduces
stays "race not modelled": the model, not only the code, needs a look.

```lean
def main (args : List String) : IO UInt32 :=
  Triage.main subject args (TriageRaces.second subject setup concurrency)
```
-/

namespace Tribrach
namespace TriageRaces

open Triage Cards

variable {m : Model}

/-- Whether one way of running reproduces the report, and how. -/
def tryVariant (sub : Subject m) (S : Setup m) (C : Concurrency m) (r : Report m)
    (V : Steps m) : Option AtOnce := do
  let ops := r.knownOps
  let (some race, _) := S.exploreFrom C V r.start ops | none
  let ruleShared := match race.kind with
    | .invariant _ => !(sub.broken r.observed).isEmpty
    | _ => false
  if !(sub.equal race.final r.observed || ruleShared) then none
  let names := ops.map S.showOp
  some { variant := V.name, problem := race.kind.text
         trace := race.trace.filter (fun (_, l) => !l.endsWith "(finished)") |>.map
           (fun (k, l) => s!"{Evidence.opLabel names k}: {l}")
         fix := V.fix }

/-- The second look: the first way of running, in the concurrency's
order, whose shortest race reproduces the report. -/
def second (sub : Subject m) (S : Setup m) (C : Concurrency m) : Second m := fun r =>
  if r.knownOps.length < 2 || !r.gaps.isEmpty then none
  else C.variants.findSome? (tryVariant sub S C r)

end TriageRaces
end Tribrach
