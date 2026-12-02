import Tribrach.Readiness

/-!
Writes and checks `tests/conformance/readiness.json`: readiness specs read
against evidence reports, with the `tribrach.readiness.v1` assessment
`Tribrach.Readiness.evaluate` writes for each, so CI scripts and agents
that read assessments agree with core.

From the repository root:

* `lake env lean --run tools/ReadinessCases.lean` checks the committed file;
* `lake env lean --run tools/ReadinessCases.lean write` rewrites it.
-/

open Lean (Json)
open Tribrach Evidence Readiness

def path : System.FilePath := "tests/conformance/readiness.json"

def claim (subject statement : String) (level : Level) (source : String) (scope : Option String := none) : Claim :=
  { subject, statement, level, source, scope }

def expiry := claim "Expiry" "An extended session never expires earlier." .proved "theorem `extend_later`"
def conserve := claim "Conservation" "Charged amounts never exceed authorized ones." .proved "theorem `charged_le_authorized`"
def v1App := claim "v1 app" "A version 1 application works on the expanded schema." .tested "replay (9 cases)" (some "PostgreSQL 16")
def v2App := claim "v2 app" "A version 2 application works on the expanded schema." .tested "replay (9 cases)" (some "PostgreSQL 16")
def retry := claim "Retry" "A retried backfill chunk keeps the invariant." .proved "theorem `step_preserves`"
def batch := claim "Interrupted batch" "An interrupted batch replays to the model's tables." .tested "replay (11 schedules)" (some "PostgreSQL 16")
def worker := claim "Worker runs" "The reconciliation worker eventually runs." .assumed "deployment"
def drains := claim "Queue drains" "Every queued charge settles." .unknown "no liveness evidence"
def lock := { claim "Lock" "The new index takes a lock that blocks writes." .refuted "DDL catalog (PostgreSQL 16)" with
  trace := ["CREATE INDEX sessions_plate ON sessions (plate)", "takes SHARE on sessions"] }
def lockOk := claim "Lock" "The new index takes a lock that blocks writes." .tested "pg_locks (20 statements)" (some "PostgreSQL 16")
def preflight := claim "Preflight" "No long transaction holds sessions." .observed "lock preflight snapshot"

def core (claims : List Claim) : Report :=
  { title := "Model", sections := [{ name := "Model", claims }],
    provenance := some { commit := some "8f3c2a1", core := some "64e8f2ff92502adaf114419ad5b6d21e34d40816", lean := "4.36.0" } }

def store (claims : List Claim) : Report :=
  { title := "Store", sections := [{ name := "Store", claims }],
    provenance := some { commit := some "d41c0e9", lean := "4.36.0", tools := [("postgres", "16.15")] } }

def obl (id : String) (kind : Kind) (statement : String) (claims : List String) (needs : Level) (mandatory := true) : Obligation :=
  { id, kind, statement, claims, needs, mandatory }

def full : Spec := { title := "sessions v1 -> v2", obligations := [
  obl "expiry" .safety "Session expiry keeps its meaning." ["Model/Expiry"] .proved,
  obl "conservation" .safety "Charges stay within authorizations." ["Model/Conservation"] .proved,
  obl "mixed-versions" .compatibility "Both application versions run on the expanded schema." ["Store/v1 app", "Store/v2 app"] .tested,
  obl "backfill" .recovery "An interrupted backfill resumes safely." ["Model/Retry", "Store/Interrupted batch"] .tested,
  obl "locks" .operations "The migration doesn't block writes." ["Store/Lock"] .tested] }

def withWorker : Spec := { full with obligations := full.obligations ++ [
  obl "reconcile" .recovery "Orphaned authorizations are reconciled." ["Model/Retry", "Model/Worker runs"] .assumed] }

def withLiveness : Spec := { full with obligations := full.obligations ++ [
  obl "drain" .liveness "Every queued charge settles." ["Store/Interrupted batch", "Model/Queue drains"] .tested] }

def withOptional : Spec := { full with obligations := full.obligations ++ [
  obl "drain" .liveness "Every queued charge settles." ["Model/Queue drains"] .tested (mandatory := false)] }

def strict : Spec := { full with obligations := full.obligations.map fun o =>
  if o.id == "backfill" then { o with needs := .proved } else o }

def missing : Spec := { full with obligations := full.obligations ++ [
  obl "rollback" .compatibility "A version 1 rollback keeps queued records." ["Store/Rollback"] .tested] }

def good : List Report := [core [expiry, conserve, retry, worker, drains], store [v1App, v2App, batch, lockOk, preflight]]

def cases : List (String × String × Spec × List Report) := [
  ("ready", "every mandatory obligation is met at the level it needs", full, good),
  ("ready-assuming", "an obligation met only by an assumed claim makes the verdict ready-assuming", withWorker, good),
  ("refuted", "a refuted claim blocks its obligation and the change", full,
    [core [expiry, conserve, retry], store [v1App, v2App, batch, lock]]),
  ("missing", "a claim no report has leaves its obligation unresolved", missing, good),
  ("too-weak", "a tested claim doesn't meet an obligation that needs proved", strict, good),
  ("liveness", "a test beside an unknown liveness claim leaves the obligation unknown, not tested", withLiveness, good),
  ("optional", "an open optional obligation is reported but doesn't block", withOptional, good),
  ("first-report-wins", "a key in two reports is read from the first", full,
    [core [expiry, conserve, retry], store [v1App, v2App, batch, lockOk],
     { title := "Old store run", sections := [{ name := "Store", claims := [lock] }] }])]

def file : Json := Json.mkObj [
  ("format", Json.str "tribrach.conformance.readiness.v1"),
  ("about", Json.str "Readiness specs read against evidence reports. Claims are found by key (Claim.key) in the reports in order; the first report with a key wins. An obligation is blocked when one of its claims is refuted; unresolved when one is missing, it lists none, or the weakest is below needs; met-assuming when it is met but some claim is assumed; met otherwise. Its level is the weakest found claim, or unknown when a claim is missing (refuted when a found one is). The verdict is not-ready when a mandatory obligation is blocked or unresolved, ready-assuming when a mandatory one is met-assuming, ready otherwise. assumptions lists every assumed claim in the reports. Written by tools/ReadinessCases.lean."),
  ("cases", Json.arr (cases.map fun (i, a, s, rs) => Json.mkObj [("id", Json.str i), ("about", Json.str a),
    ("spec", s.toJson), ("reports", Json.arr (rs.map Report.toJson).toArray),
    ("expect", (evaluate s rs).toJson)]).toArray)]

def main (args : List String) : IO UInt32 := do
  let text := file.pretty ++ "\n"
  if args == ["write"] then
    IO.FS.writeFile path text
    IO.println s!"wrote {path}: {cases.length} cases"
    return 0
  let current ← IO.FS.readFile path
  if current == text then
    IO.println s!"ok   {path}: matches Tribrach.Readiness"
    return 0
  IO.eprintln s!"{path} is out of date; run `lake env lean --run tools/ReadinessCases.lean write`"
  return 1
