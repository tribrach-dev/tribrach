import ParkingStore.Recovery
import Tribrach.Table

/-!
# `lake exe export-recovery`: crash schedules as database writes

Each schedule runs one request through the keyed design (`Keyed.step`),
with crashes at the boundaries, retries and reconciliation. The export
records what the service writes to the database on the way: a request
record when it starts, and one transaction (authorization, session,
request done) when it commits or reconciles. A crash writes nothing, and
authorizing writes nothing locally: payments is outside the database.

Before writing, the tool checks that the reference store
(`Tribrach.Table.runSteps`) ends with exactly the keyed state's rows, so a
store adapter replaying the cases tests the store the proofs assume: one
session per request key, one per authorization. Two backstop cases send
what a faulty worker might (a second session for a request, a second
authorization row for it) and must be refused.

Writes `exported/parking-recovery.tables.json`, or with `--check` fails if
it is out of date.
-/

open Lean Tribrach Schema Table Parking.Recovery

namespace RecoveryExport

def requestTy : Ty := .obj [
  req "key" (.int (some 0)),
  req "status" (.enum ["pending", "done", "failed"])]

def authTy : Ty := .obj [
  req "id" (.int (some 0)),
  req "request_key" (.int (some 0))]

def sessionTy : Ty := .obj [
  req "request_key" (.int (some 0)),
  req "auth" (.int (some 0))]

def build : Except String (List Table) := do
  return [
    ← Table.ofTy "requests" requestTy ["key"],
    ← Table.ofTy "authorizations" authTy ["id"] (unique := [["request_key"]]),
    ← Table.ofTy "sessions" sessionTy ["request_key"] (unique := [["auth"]])
      (foreignKeys := [{ cols := ["auth"], table := "authorizations", refCols := ["id"], onDelete := .restrict }])]

def tables : List Table := match build with
  | .ok ts => ts
  | .error _ => []

def _root_.Parking.Recovery.Status.name : Status → String
  | .pending => "pending" | .done => "done" | .failed => "failed"

def setStatus (st : Keyed.State) (k : Nat) (s : Status) : List Step :=
  (if (st.record k).isSome then [.delete "requests" [("key", .int k)]] else []) ++
  [.insert "requests" [("key", .int k), ("status", .text s.name)]]

/-- The transaction that stores a session for `k` with authorization `i`
(nothing new when one is stored) and marks the request done. -/
def commitTx (st : Keyed.State) (k i : Nat) : List Step :=
  (if (st.session k).isSome then []
   else [.insert "authorizations" [("id", .int i), ("request_key", .int k)],
         .insert "sessions" [("request_key", .int k), ("auth", .int i)]]) ++
  setStatus st k .done

/-- What one op writes to the database, given the state before it. -/
def writes (op : Op) (st : Keyed.State) : List Step :=
  match op, Keyed.step op st with
  | _, none => []
  | .start k, some _ => if st.record k == some .done then [] else setStatus st k .pending
  | .commit a, some _ => match st.attempts a with
    | some (k, .authorized i) => commitTx st k i
    | _ => []
  | .reconcile k, some _ => match st.auth k with
    | some i => commitTx st k i
    | none => setStatus st k .failed
  | _, some _ => []

/-- Run a schedule, collecting the writes. -/
def runWrites (ops : List Op) : List Step × Keyed.State :=
  ops.foldl (fun (out, st) op => (out ++ writes op st, (Keyed.step op st).getD st)) ([], {})

/-- The keyed state's rows for the request keys a schedule uses. -/
def rowsOf (ks : List Nat) (st : Keyed.State) : Db :=
  [("requests", ks.filterMap fun k => (st.record k).map fun s => [("key", .int k), ("status", .text s.name)]),
   ("authorizations", ks.filterMap fun k => (st.session k).map fun i => [("id", .int i), ("request_key", .int k)]),
   ("sessions", ks.filterMap fun k => (st.session k).map fun i => [("request_key", .int k), ("auth", .int i)])]

structure Case where
  id : String
  about : String
  steps : List Step
  /-- For a schedule, the keyed state it ends in. -/
  model : Option Keyed.State := none

def schedule (id about : String) (ops : List Op) : Case :=
  let (steps, st) := runWrites ops
  { id, about, steps, model := some st }

def k : Nat := 7

def schedules : List Case := [
  schedule "schedule.no-crash" "start, pay, commit, answer"
    [.start k, .authorize 0, .commit 0, .respond 0],
  schedule "schedule.crash-after-start" "a crash before paying; the retry pays once and commits"
    [.start k, .crash 0, .start k, .authorize 1, .commit 1, .respond 1],
  schedule "schedule.crash-after-pay" "a crash after paying; the retry gets the same authorization and commits once"
    [.start k, .authorize 0, .crash 0, .start k, .authorize 1, .commit 1, .respond 1],
  schedule "schedule.crash-after-pay-reconciled" "a crash after paying, no retry; reconciliation stores the session"
    [.start k, .authorize 0, .crash 0, .reconcile k],
  schedule "schedule.answer-lost" "a crash after committing loses the answer; the retry is answered from the store"
    retryAfterCommit,
  schedule "schedule.declined-reconciled" "payments declines; reconciliation finds no authorization and fails the request"
    [.start k, .decline 0, .reconcile k],
  schedule "schedule.failed-then-retried" "a failed request retried later pays and commits"
    [.start k, .decline 0, .reconcile k, .start k, .authorize 1, .commit 1, .respond 1],
  schedule "schedule.two-workers" "two attempts at once share one authorization; the second commit only marks it done"
    [.start k, .start k, .authorize 0, .authorize 1, .commit 0, .commit 1, .respond 0, .respond 1],
  schedule "schedule.reconcile-races-worker" "reconciliation settles while the worker is still running; its commit stores nothing new"
    [.start k, .authorize 0, .reconcile k, .commit 0, .respond 0]]

def backstops : List Case := [
  { id := "backstop.second-session", about := "a faulty worker's second session for a request is refused"
    steps := (runWrites [.start k, .authorize 0, .commit 0]).1 ++
      [.insert "authorizations" [("id", .int 1), ("request_key", .int 8)],
       .insert "sessions" [("request_key", .int k), ("auth", .int 1)]] },
  { id := "backstop.second-authorization", about := "a second authorization row for a request is refused"
    steps := (runWrites [.start k, .authorize 0, .commit 0]).1 ++
      [.insert "authorizations" [("id", .int 1), ("request_key", .int k)]] }]

def cases : List Case := schedules ++ backstops

def problems : List String :=
  (match build with | .ok _ => [] | .error e => [e]) ++
  (Table.issues tables).map (·.render) ++
  (cases.filterMap fun c => match c.model, runSteps tables c.steps with
    | some st, .inl db => if db.toJson == (rowsOf [k] st).toJson then none
        else some s!"{c.id}: the reference store disagrees with the keyed model"
    | some _, .inr (n, r) => some s!"{c.id}: the reference store refused step {n} ({r.reason} {r.detail})"
    | none, .inl _ => some s!"{c.id}: not refused"
    | none, .inr _ => none)

def outcomeJson (c : Case) : Json :=
  match runSteps tables c.steps with
  | .inl db => Json.mkObj [("rows", db.toJson)]
  | .inr (n, r) => Json.mkObj [("refused", Json.mkObj [("step", toJson n), ("reason", Json.str r.reason),
      ("detail", Json.str r.detail)])]

def file : Json := Json.mkObj [
  ("format", "tribrach.tables.v1"),
  ("about", "Crash and retry schedules for one parking request under the keyed design (examples/parking-postgres, ParkingStore/Recovery.lean): the database writes the service makes, with crashes at each boundary, retries and reconciliation, and two faulty writes the store must refuse. A store must reach the same rows or refuse the same step for the same reason. Written by `lake exe export-recovery`."),
  ("capabilities", Json.arr (Capability.all.map (Json.str ·.name)).toArray),
  ("tables", Json.arr (tables.map Table.toJson).toArray),
  ("cases", Json.arr (cases.map (fun c => Json.mkObj [("id", Json.str c.id), ("about", Json.str c.about),
    ("steps", Json.arr (c.steps.map Step.toJson).toArray), ("outcome", outcomeJson c)])).toArray)]

def path : System.FilePath := "exported/parking-recovery.tables.json"

def run (args : List String) : IO UInt32 := do
  if !problems.isEmpty then
    for p in problems do IO.eprintln s!"problem: {p}"
    return 1
  let text := file.pretty ++ "\n"
  if args == ["--check"] then
    if (← IO.FS.readFile path) == text then
      IO.println s!"{path} is up to date ({cases.length} cases)"
      return 0
    IO.eprintln s!"{path} is out of date; run `lake exe export-recovery`"
    return 1
  IO.FS.createDirAll "exported"
  IO.FS.writeFile path text
  IO.println s!"wrote {path}: {cases.length} cases"
  return 0

end RecoveryExport
