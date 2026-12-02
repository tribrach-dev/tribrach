import DataFlow

open Tribrach.Logic

/-- Usage: `lake exe why`. Runs the program stratum by stratum, re-checks the
whole run with `Run.check` (proved sound and complete by `Run.check_iff`),
answers each question with a full why tree, and exits non-zero if the
program can't be stratified, the check fails, the search didn't finish, or
an answer differs from the expected one. -/
def main : IO UInt32 := do
  match run DataFlow.facts DataFlow.rules with
  | .error issues =>
    for i in issues do IO.println s!"FAIL {i.render}"
    return 1
  | .ok r =>
  let mut failures : Nat := 0
  if !r.complete then
    IO.println "FAIL the engine ran out of rounds, so \"no\" answers are not complete"
    failures := failures + 1
  if !r.check then
    IO.println "FAIL the run does not pass Run.check"
    failures := failures + 1
  for q in DataFlow.questions do
    IO.println s!"## {q.ask}"
    IO.println ""
    let answers := r.query q.pattern
    if answers.isEmpty then
      IO.println "**No.** It does not follow from the facts and rules (the run is checked complete)."
      IO.println ""
    for (_, why) in answers do
      IO.println s!"**{say DataFlow.templates why.fact}** (checked)"
      IO.println ""
      for line in r.explain DataFlow.templates "" ((r.why? why.fact).getD why) do
        IO.println line
      IO.println ""
    let got := answers.map (fun a => a.2.fact.args)
    let want := q.expected
    let same := got.length == want.length && got.all (fun g => want.contains g)
    if !same then
      failures := failures + 1
      IO.println s!"FAIL expected {want}, got {got}"
      IO.println ""
  return (if failures == 0 then 0 else 1)
