import Logic

/-!
`./.lake/build/bin/scan`: runs the rules on every input in a grid built from
the thresholds the code tests (each threshold, one below and one above, plus
the extremes), and counts the distinct scenarios: inputs with the same
decisions and the same rules firing are one scenario. Edit `grid` for your
function. A count from a grid is a lower bound unless the grid covers every
boundary.
-/

open Tribrach.Logic SpecKit

def around (ts : List Int) : List Int := (ts.flatMap fun t => [t - 1, t, t + 1]).eraseDups

def grid : List Input := Id.run do
  let mut out := []
  for t in around [-41, -40, 22, 30, 45, 80, 81] do
    for h in around [-1, 0, 70, 71, 100, 101] do
      out := ⟨t, h⟩ :: out
  return out.reverse

def ruleOf : Why → String
  | .byRule _ r _ _ => r
  | _ => "given"

def signature (i : Input) : List String :=
  match model.run i.toJson with
  | .ok (_, res) => (model.outcomes res).map (fun (d, w) => s!"{d} by {ruleOf w}") |>.mergeSort (· ≤ ·)
  | .error e => [s!"error {e}"]

def main : IO Unit := do
  let mut seen : List (List String × Input) := []
  for i in grid do
    let s := signature i
    if !(seen.any (·.1 == s)) then seen := seen ++ [(s, i)]
  IO.println s!"{grid.length} inputs, {seen.length} distinct scenarios:"
  for (s, i) in seen do IO.println s!"- temp {i.temp}, humidity {i.humidity}: {", ".intercalate s}"
  -- the rules and the direct function must agree on the whole grid
  let bad := grid.filter fun i =>
    let d := direct i
    let s := signature i
    !(s.any (·.startsWith d.1)) || (d.2 != s.any (·.startsWith "alert"))
  IO.println s!"rules vs direct function: {if bad.isEmpty then "agree on every input" else s!"{bad.length} disagreements, first {repr bad.head!}"}"
