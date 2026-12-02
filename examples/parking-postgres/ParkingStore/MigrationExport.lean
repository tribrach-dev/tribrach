import ParkingStore.Migration
import ParkingStore.Export

/-!
# The version 2 migration: cases and the writer and reader matrix

`lake exe export` also writes `exported/parking-migrate.tables.json`
(`tribrach.tables.v1`, starting from version 1's tables, with the
`expand`, `contract` and `v1` versions a migrate step names) and
`MIGRATION.md`, the matrix of which writers can write and which readers can
read in each phase. Outcomes are the reference store's
(`Tribrach.Table.runStepsIn`); a store adapter replays the cases against a
real database.

Readers decode a whole `sessions` row strictly, with its wire type:

* **v1**: version 1's type, which has no `ev_charging` field;
* **v2 tolerant**: `ev_charging` optional;
* **v2 strict**: `ev_charging` required.
-/

open Lean Tribrach Schema Table Parking Payments Meters Store

namespace MigrationExport

open Export (now put)

def a1 : Auth := ⟨"auth-1", 500, "CAD"⟩
def a2 : Auth := ⟨"auth-2", 300, "CAD"⟩
def s1 : Session := ⟨"s-1001", "A1", "AB12CD", now, now + 3600, 500, "CAD", "auth-1"⟩
def s2 : Session := ⟨"s-1002", "B2", "EV42XYZ9", now, now + 1800, 300, "CAD", "auth-2"⟩

def toExpand : List Step := [.migrate "expand"]
def toContract : List Step := [.migrate "expand", .migrate "contract"]

/-- A backfill, written as the core format's delete then insert: a real
store would update the row in place. -/
def backfill (s : Session) (ev : Bool) : List Step :=
  [.delete "sessions" [("id", .text s.id)], .insert "sessions" (s.row ++ [("ev_charging", .bool ev)])]

structure Case where
  id : String
  about : String
  steps : List Step
  /-- Whether the reference store must keep every step. -/
  stores : Bool

def cases : List Case := [
  ⟨"expand.v1-writer", "version 1 writers keep working after expand; their sessions have no answer",
    writeV1 a1 s1 ++ toExpand ++ writeV1 a2 s2, true⟩,
  ⟨"expand.v2-writer", "a version 2 writer stores the answer and queues a car that will charge",
    toExpand ++ writeV2 a1 s1 true now ++ writeV2 a2 s2 false now, true⟩,
  ⟨"expand.v2-writer-too-early", "a version 2 writer deployed before expand is refused: the column isn't there",
    writeV2 a1 s1 true now, false⟩,
  ⟨"expand.v1-rewrite-loses-answer", "a version 1 writer that rewrites a whole session drops its answer, and the queue row goes with it",
    toExpand ++ writeV2 a1 s1 true now ++ [.delete "sessions" [("id", .text s1.id)], .insert "sessions" s1.row], true⟩,
  ⟨"contract.old-rows", "contract is refused while a session stored by a version 1 writer has no answer",
    writeV1 a1 s1 ++ toContract, false⟩,
  ⟨"contract.after-backfill", "once every old session has an answer, contract goes through",
    writeV1 a1 s1 ++ toExpand ++ backfill s1 false ++ [.migrate "contract"], true⟩,
  ⟨"contract.v1-writer", "after contract, a version 1 writer still running is refused",
    toContract ++ writeV1 a1 s1, false⟩,
  ⟨"contract.v2-writer", "after contract, version 2 writers work",
    toContract ++ writeV2 a1 s1 true now, true⟩,
  ⟨"rollback.loses-answers", "rolling back to version 1 drops every answer and the whole queue",
    toExpand ++ writeV2 a1 s1 true now ++ writeV1 a2 s2 ++ [.migrate "v1"], true⟩]

def run (steps : List Step) : Db ⊕ (Nat × Refusal) := runStepsIn versions tables steps

/-! ## The matrix -/

structure Phase where
  name : String
  steps : List Step
  tables : List Table

def phases : List Phase := [⟨"v1", [], tables⟩, ⟨"expand", toExpand, tablesOf "expand"⟩,
  ⟨"contract", toContract, tablesOf "contract"⟩]

def writers : List (String × List Step) := [("v1", writeV1 a1 s1), ("v2", writeV2 a1 s1 true now)]

def readers : List (String × Ty) :=
  [("v1", sessionTy), ("v2 tolerant", sessionTyExpand), ("v2 strict", sessionTyContract)]

/-- What a writer gets in a phase: its rows, or the reason it is refused. -/
def write (p : Phase) (w : List Step) : Except String (List Row) :=
  match run (p.steps ++ w) with
  | .inl db => .ok (db.rows "sessions")
  | .inr (_, r) => .error s!"{r.reason} {r.detail}"

def reads (p : Phase) (ty : Ty) (rows : List Row) : Bool :=
  match tableNamed p.tables "sessions" with
  | some t => rows.all fun r => ty.check (rowJson t r)
  | none => false

def cell (p : Phase) (w : List Step) : String :=
  match write p w with
  | .error why => s!"refused ({why})"
  | .ok rows => "stored; read by " ++
    match readers.filter (fun (_, ty) => reads p ty rows) with
    | [] => "no reader"
    | rs => ", ".intercalate (rs.map (·.1))

def matrix : String :=
  "| Phase | " ++ " | ".intercalate (writers.map (s!"{·.1} writer")) ++ " |\n" ++
  "| --- |" ++ String.join (writers.map fun _ => " --- |") ++ "\n" ++
  String.join (phases.map fun p => s!"| {p.name} | " ++ " | ".intercalate (writers.map (cell p ·.2)) ++ " |\n")

def markdown : String :=
  "# Version 2 migration: who can write and read in each phase\n\n" ++
  "Written by `lake exe export` from the reference store; see `ParkingStore/Migration.lean`. " ++
  "A writer writes one session (the v2 writer's car will charge). A reader decodes whole `sessions` rows " ++
  "strictly with its wire type: v1 has no `ev_charging`, v2 tolerant has it optional, v2 strict requires it.\n\n" ++
  matrix ++ "\n" ++
  "What it shows:\n\n" ++
  "- **Deploy order.** The v2 writer is refused until expand has run, so the migration ships before the writer.\n" ++
  "- **Strict old readers.** A v1 reader that decodes whole rows can't read a v2 writer's session, so readers move to v2 (tolerant) before writers do.\n" ++
  "- **Contract breaks v1 writers.** After contract every v1 write is refused, and contract itself is refused while an old session has no answer (`contract.old-rows`), so it waits for the last v1 writer and a backfill.\n" ++
  "- **Lost answers.** A v1 writer that rewrites a whole row during expand drops the answer, and the queue row is deleted with it (`expand.v1-rewrite-loses-answer`). A rollback to v1 drops every answer and the queue (`rollback.loses-answers`; `expand_shrink_iff` says exactly what is lost).\n"

/-! ## Checks before writing -/

def problems : List String :=
  (match buildVersions with | .ok _ => [] | .error e => [e]) ++
  (versions.flatMap fun (v, ts) => (Table.issues ts).map (s!"{v}: " ++ ·.render)) ++
  (cases.filterMap fun c => match run c.steps, c.stores with
    | .inl _, false => some s!"{c.id}: stored, expected a refusal"
    | .inr (k, r), true => some s!"{c.id}: step {k} refused ({r.reason} {r.detail})"
    | _, _ => none)

def outcomeJson (c : Case) : Json :=
  match run c.steps with
  | .inl db => Json.mkObj [("rows", db.toJson)]
  | .inr (k, r) => Json.mkObj [("refused", Json.mkObj [("step", toJson k), ("reason", Json.str r.reason),
      ("detail", Json.str r.detail)])]

def file : Json := Json.mkObj [
  ("format", "tribrach.tables.v1"),
  ("about", "Persisted parking sessions, version 1 to 2 (examples/parking-postgres, ParkingStore/Migration.lean): expand adds sessions.ev_charging (nullable) and charge_queue, contract makes ev_charging required, v1 rolls back. Cases mix version 1 and 2 writers with the migrations. A store must reach the same rows or refuse the same step for the same reason. Written by `lake exe export`."),
  ("capabilities", Json.arr (Capability.all.map (Json.str ·.name)).toArray),
  ("tables", Json.arr (tables.map Table.toJson).toArray),
  ("versions", Json.arr (versions.map (fun (v, ts) => Json.mkObj [("name", Json.str v),
    ("tables", Json.arr (ts.map Table.toJson).toArray)])).toArray),
  ("cases", Json.arr (cases.map (fun c => Json.mkObj [("id", Json.str c.id), ("about", Json.str c.about),
    ("steps", Json.arr (c.steps.map Step.toJson).toArray), ("outcome", outcomeJson c)])).toArray)]

def outputs : List (System.FilePath × String) :=
  [("exported/parking-migrate.tables.json", file.pretty ++ "\n"), ("MIGRATION.md", markdown)]

/-- Write every output, or with `--check` fail if any is out of date. -/
def runAll (args : List String) : IO UInt32 := do
  let problems := Export.problems ++ problems
  if !problems.isEmpty then
    for p in problems do IO.eprintln s!"problem: {p}"
    return 1
  let all := (Export.path, Export.file.pretty ++ "\n") :: outputs
  if args == ["--check"] then
    let mut stale := false
    for (path, text) in all do
      if (← IO.FS.readFile path) != text then
        IO.eprintln s!"{path} is out of date; run `lake exe export`"
        stale := true
    if stale then return 1
    IO.println s!"up to date: {Export.cases.length} cases, {cases.length} migration cases"
    return 0
  IO.FS.createDirAll "exported"
  for (path, text) in all do
    IO.FS.writeFile path text
    IO.println s!"wrote {path}"
  return 0

end MigrationExport
