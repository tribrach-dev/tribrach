import ParkingStore
import Tribrach.Evidence

/-!
# The persisted parking sessions report

`lake exe report` prints it, `--write REPORT.md` writes it and `--json`
prints `tribrach.evidence.v1`. Proofs are about the model; the table checks
are about the exported cases; what a real database does is only known once
a store adapter replays them, so those claims stay `unknown` here.
-/

open Tribrach Tribrach.Evidence Tribrach.Table Parking.Store Parking.Recovery

def designName (d : Parking.Backfill.Design) : String :=
  match d.guarded, d.dualWrite with
  | false, false => "naive (no version guard, version 1 writers still running)"
  | true, false => "version guard only (version 1 writers still running)"
  | false, true => "dual writes only (no version guard)"
  | true, true => "guarded (dual writes and a version guard)"

def searchDepth : Nat := 7

def backfillSearch : List Claim :=
  [Parking.Backfill.naive, ⟨true, false⟩, ⟨false, true⟩, Parking.Backfill.guarded].map fun d =>
    let (found, n) := Parking.Backfill.search d searchDepth
    match found with
    | some trace =>
      { subject := s!"backfill search: {designName d}"
        statement := s!"Bounded search finds a violation in the {designName d} design: " ++
          ", ".intercalate (trace.map Parking.Backfill.Op.render)
        level := .checked, source := "Parking.Backfill.search", scope := some s!"{n} sequences of up to {searchDepth} ops, chunks of 1" }
    | none =>
      { subject := s!"backfill search: {designName d}"
        statement := s!"Bounded search finds no violation in the {designName d} design."
        level := .checked, source := "Parking.Backfill.search", scope := some s!"{n} sequences of up to {searchDepth} ops, chunks of 1" }

def report : Report where
  title := "Verification report: persisted parking sessions"
  sections := [
    { name := "Model (Lean)"
      claims := [
        Claim.ofProof "Parking.Store.persist_preserves" "After any request, every stored session has an authorization for its amount and currency, a known zone, a valid length, the zone's charge for it, and unique ids." "Parking.Store.persist_preserves" persist_preserves,
        Claim.ofProof "Parking.Store.persist_rejected_keeps" "A request that isn't started stores nothing." "Parking.Store.persist_rejected_keeps" persist_rejected_keeps,
        Claim.ofProof "Parking.Store.persist_started_stored" "A started answer means the session is stored with the answer's charge and expiry." "Parking.Store.persist_started_stored" persist_started_stored,
        Claim.ofProof "Parking.Store.runAll_inv" "Any sequence of valid requests from an empty store keeps every invariant." "Parking.Store.runAll_inv" runAll_inv,
        Claim.ofProof "Parking.Host.vectors_keep_invariants" "Every state in the host replay vectors keeps every invariant, so a store layer that matches them never holds a state the model rejects." "Parking.Host.vectors_keep_invariants" Parking.Host.vectors_keep_invariants] },
    { name := "Tables and cases"
      claims := [
        { subject := "model rows", statement := "On every model case, the reference store ends with exactly the model's rows."
          level := if Export.problems.isEmpty then .checked else .refuted, source := "lake exe export"
          scope := some s!"{Export.modelCases.length} model cases" },
        { subject := "row checks", statement := "Every inserted row's table checks agree with its wire type's Ty.check."
          level := if Export.problems.isEmpty then .checked else .refuted, source := "lake exe export"
          scope := some s!"{(Export.cases.flatMap Export.inserted).length} rows in {Export.cases.length} cases" }] },
    { name := "Backfill under concurrent writes: bounded search"
      claims := backfillSearch },
    { name := "Backfill under concurrent writes: safety (Lean)"
      claims := [
        Claim.ofProof "Parking.Backfill.step_preserves" "With dual writes and a version-guarded UPDATE, every application write, backfill step, crash and retried chunk keeps each row's new column empty or exactly f(old), and filled below the marker. Proved for any per-row transformation f." "Parking.Backfill.step_preserves" @Parking.Backfill.step_preserves,
        Claim.ofProof "Parking.Backfill.model_preserves" "As a relational model, every allowed trace keeps that invariant (Tribrach.trace_preserves)." "Parking.Backfill.model_preserves" @Parking.Backfill.model_preserves,
        Claim.ofProof "Parking.Backfill.complete_of_marker" "Once the marker passes every id, the table is validated: every row's new column is f(old)." "Parking.Backfill.complete_of_marker" @Parking.Backfill.complete_of_marker,
        Claim.ofProof "Parking.Backfill.naive_lost_update" "In the naive design, an extension between a chunk's read and its write is overwritten with the old length." "Parking.Backfill.naive_lost_update" Parking.Backfill.naive_lost_update,
        Claim.ofProof "Parking.Backfill.naive_marker_lies" "In the naive design, the marker can pass every id it saw while a later row has no value." "Parking.Backfill.naive_marker_lies" Parking.Backfill.naive_marker_lies] },
    { name := "Backfill under concurrent writes: progress"
      claims := [
        Claim.ofProof "Parking.Backfill.finish" "If the worker runs whole chunks often enough, the marker passes every id within as many chunks as there are rows left, and the table is validated." "Parking.Backfill.finish" @Parking.Backfill.finish,
        { subject := "backfill fairness", statement := "The worker eventually runs whole chunks, and the application doesn't keep inserting faster than it backfills. Nothing here says when."
          level := .assumed, source := "assumption of Parking.Backfill.finish" },
        { subject := "backfill store facts", statement := "Ids only grow, each step is one transaction, every application write bumps the row's version, and the validation query runs before the column is made required."
          level := .assumed, source := "assumptions of Parking.Backfill; the PostgreSQL fixture (tribrach-data) tests the conflicting writes" }] },
    { name := "Crash recovery: the naive design (Lean)"
      claims := [
        Claim.ofProof "Parking.Recovery.naive_retry_charges_twice" "Without an idempotency key, a crash after storing and the client's retry give two authorizations and two sessions for one request." "Parking.Recovery.naive_retry_charges_twice" naive_retry_charges_twice,
        Claim.ofProof "Parking.Recovery.naive_orphan_invisible" "Without a request record, a crash after paying leaves an authorization that nothing stored points to." "Parking.Recovery.naive_orphan_invisible" naive_orphan_invisible] },
    { name := "Crash recovery: safety of the keyed design (Lean)"
      claims := [
        Claim.ofProof "Parking.Recovery.Keyed.step_preserves" "Every step, crash, retry and reconciliation keeps it: stored sessions have payments' authorization for their request, a success means a stored session, and every authorization's request has a record." "Parking.Recovery.Keyed.step_preserves" @Keyed.step_preserves,
        Claim.ofProof "Parking.Recovery.Keyed.model_preserves" "As a relational model, every allowed trace keeps the invariant (Tribrach.trace_preserves)." "Parking.Recovery.Keyed.model_preserves" Keyed.model_preserves,
        Claim.ofProof "Parking.Recovery.Keyed.one_auth_each" "No authorization backs two requests' sessions." "Parking.Recovery.Keyed.one_auth_each" @Keyed.one_auth_each,
        Claim.ofProof "Parking.Recovery.Keyed.orphan_visible" "An authorization with no session belongs to a request whose record isn't done, which reconciliation works through." "Parking.Recovery.Keyed.orphan_visible" @Keyed.orphan_visible,
        Claim.ofProof "Parking.Recovery.keyed_retry_once" "On the schedule that charges the naive design twice, the keyed design pays once, stores one session and answers the client." "Parking.Recovery.keyed_retry_once" keyed_retry_once] },
    { name := "Crash recovery: progress of the keyed design"
      claims := [
        Claim.ofProof "Parking.Recovery.Keyed.drain" "Once no attempt is running, reconciling every request with a record leaves none pending and every authorization with its session." "Parking.Recovery.Keyed.drain" @Keyed.drain,
        { subject := "reconciler runs", statement := "A reconciler eventually visits every request not done, and retries stop or succeed. Nothing here says when."
          level := .assumed, source := "assumption of Parking.Recovery.Keyed.drain" }] },
    { name := "Crash recovery: assumptions"
      claims := [
        { subject := "payments idempotent", statement := "Payments answers the same idempotency key with the same authorization, and answers reconciliation's query. It is simulated deterministically (Keyed.pay)."
          level := .assumed, source := "assumption of the model; test against the payments sandbox" },
        { subject := "one session per request", statement := "The store keeps one session per request key and one per authorization, and a commit's writes land together."
          level := .assumed, source := "the unique keys in exported/parking-recovery.tables.json; a database replay tests them" },
        { subject := "recovery schedules", statement := "On every crash schedule, the reference store ends with exactly the keyed model's rows, and both faulty writes are refused."
          level := if RecoveryExport.problems.isEmpty then .checked else .refuted, source := "lake exe export-recovery"
          scope := some s!"{RecoveryExport.schedules.length} schedules and {RecoveryExport.backstops.length} faulty writes" }] },
    { name := "Version 2 migration (Lean)"
      claims := [
        Claim.ofProof "Parking.Store.expand_inv" "The expand migration keeps every version 1 invariant and queues nothing." "Parking.Store.expand_inv" @expand_inv,
        Claim.ofProof "Parking.Store.shrink_inv" "A rollback to version 1 keeps every version 1 invariant." "Parking.Store.shrink_inv" @shrink_inv,
        Claim.ofProof "Parking.Store.expand_shrink_iff" "A rollback loses something exactly when a session had an EV answer or a car was queued." "Parking.Store.expand_shrink_iff" expand_shrink_iff] },
    { name := "Version 2 migration (cases)"
      claims := [
        { subject := "migration cases", statement := "Each migration case stores or is refused as MIGRATION.md says: v2 writers only after expand, v1 writers refused after contract, contract refused while an old session has no answer."
          level := if MigrationExport.problems.isEmpty then .checked else .refuted, source := "lake exe export"
          scope := some s!"{MigrationExport.cases.length} cases over {MigrationExport.phases.length} phases" }] },
    { name := "In a database"
      claims := [
        { subject := "backfill fixture", statement := "On PostgreSQL, a chunk's UPDATE racing an application write loses the write without a version guard and keeps it with one, and an interrupted backfill resumes from its marker."
          level := .unknown, source := "the backfill fixture in tribrach-data" },
        { subject := "replay", statement := "A real database reaches the same rows, or refuses the same step for the same reason, on every case."
          level := .unknown, source := "replay exported/parking.tables.json with a store adapter (tribrach-data)" },
        { subject := "recovery replay", statement := "A real database reaches the same rows on every crash schedule and refuses both faulty writes."
          level := .unknown, source := "replay exported/parking-recovery.tables.json with a store adapter (tribrach-data)" },
        { subject := "migration replay", statement := "A real database migrates the same way, or refuses the same step for the same reason, on every migration case."
          level := .unknown, source := "replay exported/parking-migrate.tables.json with a store adapter (tribrach-data)" },
        { subject := "paid", statement := "Stored sessions' authorizations match their amount and currency, which spans two rows and no constraint holds."
          level := .unknown, source := "a query over the stored rows after the model cases (tribrach-data)" },
        { subject := "priced", statement := "Stored sessions' expiry and charge follow from the zone and length, which spans columns and no constraint holds."
          level := .unknown, source := "a query over the stored rows after the model cases (tribrach-data)" }] },
    { name := "In host code"
      claims := [
        { subject := "host replay", statement := "The Go store layer gives the same reply and keeps the same sessions and authorizations after every request."
          level := .unknown, source := "replay exported/parking.vectors.json with tribrach-go" },
        { subject := "host link", statement := "The Go function linked to Parking.Store.persist was checked against the model's current stamp."
          level := .unknown, source := "go vet with tribrach-go over exported/parking.manifest.json" }] }]

def main (args : List String) : IO UInt32 := report.main args
