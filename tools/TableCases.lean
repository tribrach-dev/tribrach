import Tribrach.TableSuite

/-!
Writes and checks `tests/conformance/tables.json`: what a store adapter must
do with the neutral tables and cases in `Tribrach.TableSuite`, as
`Tribrach.Table` does it.

From the repository root:

* `lake env lean --run tools/TableCases.lean` checks the committed file;
* `lake env lean --run tools/TableCases.lean write` rewrites it.

Each table comes from an object type with `Table.ofTy`. For every check
there is a case whose last insert breaks it, and further cases cover primary
and unique keys, foreign keys and each delete rule, and migrations to the
named `versions` (a column added or made required, a table dropped, a new
unique key). Before writing, the tool
also checks in Lean that every row's checks agree with the object type's
own `Ty.check` on the wire object the row stands for, so the table rules
and the wire rules can't drift apart.
-/

open Lean Tribrach Schema Table TableSuite

/-! ## The file -/

def outcomeJson (c : Case) : Json :=
  match runStepsIn versions tables c.steps with
  | .inl db => Json.mkObj [("rows", db.toJson)]
  | .inr (k, r) => Json.mkObj [("refused", Json.mkObj [("step", toJson k), ("reason", Json.str r.reason),
      ("detail", Json.str r.detail)])]

def file : Json := Json.mkObj [
  ("format", "tribrach.tables.v1"),
  ("about", "What a store adapter must do: create these tables, run each case's steps against an empty store, and reach the same rows or refuse the same step for the same reason. A check the adapter's store can't enforce is enforced by the app's decoders instead; the outcome must be the same either way. A migrate step moves to one of the named versions: rows keep their values in kept columns (new columns null, dropped ones gone), dropped tables' rows go, and every row must pass the new tables' checks and keys as if inserted again in table order, else the step is refused for the reason that insert would give. Later steps use the new tables. Written by tools/TableCases.lean."),
  ("capabilities", Json.arr (Capability.all.map (Json.str ·.name)).toArray),
  ("tables", Json.arr (tables.map Table.toJson).toArray),
  ("versions", Json.arr (versions.map (fun (v, ts) => Json.mkObj [("name", Json.str v),
    ("tables", Json.arr (ts.map Table.toJson).toArray)])).toArray),
  ("cases", Json.arr (allCases.map (fun c => Json.mkObj [("id", Json.str c.id), ("about", Json.str c.about),
    ("steps", Json.arr (c.steps.map Step.toJson).toArray), ("outcome", outcomeJson c)])).toArray)]

def path : System.FilePath := "tests/conformance/tables.json"

def main (args : List String) : IO UInt32 := do
  if !problems.isEmpty then
    for p in problems do IO.eprintln s!"problem: {p}"
    return 1
  let text := file.pretty ++ "\n"
  if args == ["write"] then
    IO.FS.writeFile path text
    IO.println s!"wrote {path}: {allCases.length} cases"
    return 0
  let current ← IO.FS.readFile path
  if current == text then
    IO.println s!"ok   {path}: {allCases.length} cases match Tribrach.Table"
    return 0
  IO.eprintln s!"{path} is out of date; run `lake env lean --run tools/TableCases.lean write`"
  return 1
