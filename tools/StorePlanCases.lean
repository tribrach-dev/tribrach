import Tribrach.StorePlan

/-!
Writes and checks `tests/conformance/store-plan.json`: run plans, runs (what
a runner saw) and what core reads from them, each case's outcome and the
evidence claim, so every runner reports the same thing for the same run.

* `lake env lean --run tools/StorePlanCases.lean` checks the committed file;
* `lake env lean --run tools/StorePlanCases.lean write` rewrites it.
-/

open Lean (Json)
open Tribrach StorePlan

def path : System.FilePath := "tests/conformance/store-plan.json"

def item (id : String) (qty : Int) : Json := Json.mkObj [("id", Json.str id), ("qty", Lean.toJson qty)]

def sel : Action := .sql "SELECT id, qty FROM items ORDER BY id"

def plan : Plan where
  store := "example-sql"
  dialect := "example-sql.v1"
  servers := ">=1"
  source := some "tests/conformance/store-plan.json"
  claim := ⟨"In a database", "replay", "A real store reaches the same rows, or refuses the same step for the same reason, on every case."⟩
  setup := ["CREATE TABLE items (id text PRIMARY KEY, qty bigint NOT NULL CONSTRAINT items_c1 CHECK (qty >= 0))"]
  cases := [
    { id := "insert-and-read", about := "a stored row reads back"
      steps := [{ action := .sql "INSERT INTO items (id, qty) VALUES ($1, $2)" [Json.str "a", Lean.toJson (2 : Nat)] },
                { action := sel, expect := .rows [item "a" 2] }] },
    { id := "check-refused", about := "a negative quantity is refused by the check, named as core names it"
      steps := [{ action := .sql "INSERT INTO items (id, qty) VALUES ('a', -1)"
                  expect := .refused ⟨"check", "items.qty.range"⟩ "23514" (some "items_c1") },
                { action := sel, expect := .rows [] }] },
    { id := "duplicate-refused", about := "a second row with a stored id is refused by the primary key"
      steps := [{ action := .sql "INSERT INTO items (id, qty) VALUES ('a', 1)" },
                { action := .sql "INSERT INTO items (id, qty) VALUES ('a', 2)"
                  expect := .refused ⟨"primary-key", "id"⟩ "23505" (some "items_pkey") }] },
    { id := "writer-waits", about := "a second writer waits for the first to commit, then sees its row"
      sessions := ["a", "b"]
      steps := [{ session := "a", action := .begin },
                { session := "a", action := .sql "INSERT INTO items (id, qty) VALUES ('x', 1)" },
                { session := "b", action := .sql "INSERT INTO items (id, qty) VALUES ('x', 2)", expect := .blocks 200 },
                { session := "a", action := .commit },
                { session := "b", action := .await, expect := .refused ⟨"primary-key", "id"⟩ "23505" (some "items_pkey") }] },
    { id := "index-lock", about := "building an index takes a lock that blocks writes"
      sessions := ["a"]
      steps := [{ session := "a", action := .begin },
                { session := "a", action := .sql "CREATE INDEX items_qty ON items (qty)" },
                { session := "a", action := .probe "locks" [Json.str "items"], expect := .value (Json.arr #[Json.str "ShareLock"]) },
                { session := "a", action := .rollback }] }]

def okObs : List (String × List Observed) := [
  ("insert-and-read", [.ok, .rows [item "a" 2]]),
  ("check-refused", [.refused "23514" (some "items_c1"), .rows []]),
  ("duplicate-refused", [.ok, .refused "23505" (some "items_pkey")]),
  ("writer-waits", [.ok, .ok, .blocked, .ok, .refused "23505" (some "items_pkey")]),
  ("index-lock", [.ok, .ok, .value (Json.arr #[Json.str "ShareLock"]), .ok])]

def withCase (id : String) (os : List Observed) : List (String × List Observed) :=
  okObs.map fun (i, o) => if i == id then (i, os) else (i, o)

def runs : List (String × String × Run) := [
  ("all-agree", "every step agrees: the claim is tested, scoped to the server", { server := "Example SQL 1.0", cases := okObs }),
  ("wrong-rows", "a query returns other rows: the claim is refuted, with the first difference",
    { server := "Example SQL 1.0", cases := withCase "insert-and-read" [.ok, .rows [item "a" 3]] }),
  ("other-constraint", "the store refuses, but by another constraint than core's: refuted",
    { server := "Example SQL 1.0", cases := withCase "check-refused" [.refused "23514" (some "items_qty_check")] }),
  ("did-not-block", "the second writer didn't wait: refuted at that step",
    { server := "Example SQL 1.0", cases := withCase "writer-waits" [.ok, .ok, .refused "23505" (some "items_pkey")] }),
  ("store-failed", "the connection dropped: unknown, which says nothing about the rules",
    { server := "Example SQL 1.0", cases := withCase "index-lock" [.ok, .failed "connection reset"] }),
  ("not-run", "a case the run left out: unknown",
    { server := "Example SQL 1.0", cases := okObs.filter (·.1 != "index-lock") }),
  ("difference-wins", "a difference and a failure in one run: refuted, since the difference is evidence",
    { server := "Example SQL 1.0", cases := (withCase "insert-and-read" [.ok, .rows []]).map fun (i, o) =>
        if i == "index-lock" then (i, [.failed "timeout"]) else (i, o) })]

def file : Json := Json.mkObj [
  ("format", Json.str "tribrach.conformance.store-plan.v1"),
  ("about", Json.str "Run plans (tribrach.store-plan.v1), runs (tribrach.store-run.v1: one observation per step a runner ran, stopping a case at the first that disagrees) and what core reads from them (Tribrach.StorePlan). A step's observation agrees when it is ok for ok, blocked for blocks, the same code and constraint for refused (core's reason is the plan's), and equal JSON for rows (in order) and value. Walking a case's steps from 1: the first failed observation is an error, the first disagreement differs, a missing observation is an error; a case not in the run is an error at step 0. The claim is refuted if any case differs (trace: each differing case), else unknown if any case is not ok (trace: those cases), else tested; scope '<cases> cases on <server>', source '<store> run plan (<dialect>)'. Written by tools/StorePlanCases.lean."),
  ("plan", plan.toJson),
  ("runs", Json.arr (runs.map fun (id, about, r) => Json.mkObj [("id", Json.str id), ("about", Json.str about),
    ("run", r.toJson),
    ("outcomes", Json.arr ((plan.outcomes r).map fun (i, o) => (Json.mkObj [("case", Json.str i)]).mergeObj o.toJson).toArray),
    ("claim", (plan.evidence r).toJson)]).toArray)]

-- The rules hold on these runs.
#guard (runs.map fun (_, _, r) => (plan.evidence r).level.name) ==
  ["tested", "refuted", "refuted", "refuted", "unknown", "unknown", "refuted"]
-- Plans and runs read back.
#guard (Plan.fromJson? plan.toJson).toOption.map (·.toJson) == some plan.toJson
#guard runs.all fun (_, _, r) => (Run.fromJson? r.toJson).toOption.map (·.toJson) == some r.toJson

def main (args : List String) : IO UInt32 := do
  let text := file.pretty ++ "\n"
  if args == ["write"] then
    IO.FS.writeFile path text
    IO.println s!"wrote {path}: {plan.cases.length} cases, {runs.length} runs"
    return 0
  if (← IO.FS.readFile path) == text then
    IO.println s!"ok   {path}: matches Tribrach.StorePlan"
    return 0
  IO.eprintln s!"{path} is out of date; run `lake env lean --run tools/StorePlanCases.lean write`"
  return 1
