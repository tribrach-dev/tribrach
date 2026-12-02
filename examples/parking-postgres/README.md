# Persisted parking sessions

The DTO example (`../dto-parking`) proves that `meters.start` only starts a
session payments authorized, for exactly the minutes asked. This example
writes those sessions down and asks the same of the stored rows.

- `ParkingStore/Model.lean`: the persisted state (authorizations and
  sessions), `persist` (run `Meters.start`, then record the authorization
  and the session, refusing ids already stored), and the invariants:
  every stored session is **paid** (an authorization with its amount and
  currency), **priced** (known zone, valid length, expiry and charge that
  follow from them, CAD) and **unique** (session ids, authorization ids,
  one session per authorization). `persist_preserves` proves they hold
  after any request; `persist_rejected_keeps` and `persist_started_stored`
  tie the answer to what is stored.
- `ParkingStore/Tables.lean`: the two tables from wire types
  (`Table.ofTy`), keys and a restricting foreign key, the mapping from the
  model's state to rows, and which invariant each constraint holds. Two
  can't be constraints, because they span rows or columns.
- `lake exe export` writes `exported/parking.tables.json` in the format of
  core's `tests/conformance/tables.json`: model cases (the rows `persist`
  stores for some requests, checked against the reference store) and
  constraint cases (rows a faulty writer might send).
- `ParkingStore/Backfill.lean`: version 2 adds a column computed from an
  old one (length in minutes from seconds), filled by a chunked backfill
  (read a chunk, write it, store the marker) while the application keeps
  inserting and extending sessions, with crashes anywhere. A bounded search
  over every interleaving of up to 7 steps finds the lost update and the
  lying marker when either coordination rule is missing (dual writes from
  every application writer, and an UPDATE guarded by the row's version),
  and none with both. For that design `step_preserves` proves the column
  is always empty or exactly `f old` for any per-row `f`, and filled below
  the marker, so retried chunks can't corrupt it. `complete_of_marker` makes
  the marker's completion a validated table, and `finish` is the progress
  claim under a fairness assumption.
- `ParkingStore/Recovery.lean`: paying and storing as separate steps,
  with a crash possible at every boundary and clients that retry. The
  naive design charges a retried request twice and can leave an
  authorization nothing records (both shown by `decide` on concrete
  schedules). The keyed design (idempotency key, a request record written
  first, one commit transaction, a reconciler) keeps its invariant through
  every step, crash and reconciliation (`Keyed.step_preserves`, and any
  trace through `Tribrach.RelModel`), and `Keyed.drain` is the progress
  claim: once attempts stop, reconciliation settles every request. Safety,
  progress and the assumptions (payments idempotent per key, one session
  per request in the store, the reconciler runs) are reported apart.
- `lake exe export-recovery` writes `exported/parking-recovery.tables.json`:
  the database writes the keyed design makes on nine crash schedules,
  checked against the model's state, and two faulty writes the store must
  refuse.
- `ParkingStore/Migration.lean`: version 2 asks whether the car will
  charge and queues those that will. It ships as **expand** (a nullable
  `sessions.ev_charging` column and a `charge_queue` table) then
  **contract** (the column required), with **v1** as the rollback.
  `expand_inv` and `shrink_inv` prove both directions keep version 1's
  invariants; `expand_shrink_iff` says exactly what a rollback loses.
- `lake exe export` also writes `exported/parking-migrate.tables.json`
  (version 1 and 2 writers mixed with the migrations, with the versions a
  migrate step names) and [MIGRATION.md](MIGRATION.md), the matrix of which
  writer can write and which reader can read in each phase. It shows the
  deploy order (migration before the v2 writer, tolerant readers before
  either), that contract breaks any v1 writer still running and waits for
  a backfill, and that a whole-row v1 rewrite or a rollback drops answers.
- `ParkingStore/Host.lean` writes, on every build, the files the language
  instruments read: `exported/parking.manifest.json` links
  `Parking.Store.persist` to the Go store function with its stamp (for
  `go vet` with tribrach-go), and `exported/parking.vectors.json`
  (`parking.store.v1`) replays the same requests as the model cases, giving
  the reply and every stored session and authorization after each one.
  `vectors_keep_invariants` proves every state in them keeps the
  invariants. One set of scenarios feeds both the SQL replay and the code
  replay, so they can't disagree about what correct means.
- `lake exe report` writes [REPORT.md](REPORT.md). Proofs are `proved`, the
  checks on the exported cases are `checked`, and what a real database does
  is `unknown` until a store adapter replays the cases. The PostgreSQL
  adapter in tribrach-data does that, with a query for the two invariants
  no constraint holds, and reports them as `tested`.

Boundaries: Lean proves properties of this model, not of PostgreSQL. An
authorization isn't a captured payment. Payments is simulated, so its
idempotency is an assumption to test against its sandbox, not a result.
