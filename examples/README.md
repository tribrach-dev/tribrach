# Examples

Each folder is a self-contained project that CI builds; if it has a
`check.sh`, CI runs that too. Examples are neutral:
they never contain code or data from a real application.

| Example | Shows |
| --- | --- |
| [counter](counter) | The smallest model and its proofs |
| [shipments](shipments) | A relational contract: refusals, failures and several valid outcomes per operation |
| [feedback-sources](feedback-sources) | Pulling feedback from an issue form, a crash reporter and a helpdesk into triage, and routing each verdict back, offline |
| [feedback-triage](feedback-triage) | Replaying user feedback against the model to sort code bugs from spec questions |
| [specpack-http](specpack-http) | An example spec pack (not the published one): HTTP status and retry rules from RFC 9110 with parameters, inherited by a retrying client through a view, with a declared override and negative cases for undeclared, changed and out-of-bounds settings |
| [rule-cards](rule-cards) | The smallest use of the rule cards library: a two-seat booking model, its rules and seeded bugs, and the generated page |
| [booking-race](booking-race) | Interleaving search: two bookings started together find a race in "read, then write", and a conditional write closes it; plus the verification report built from proofs, cards and searches |
| [account-actor](account-actor) | An actor that awaits between its check and its withdrawal: the search finds the race, a one-at-a-time proof can't see it, and a proof about each step covers any number of calls; triage of overlapping calls, including a race the model is too coarse to see |
| [event-feed](event-feed) | Exact reproduction: the shortest interleaving in which a feed's consumer skips an entry, replayed step by step on PostgreSQL by tribrach-data, and a locked counter (steps that wait on a lock) that fixes it; [REPRO.md](event-feed/REPRO.md) is the bug story |
| [data-flow](data-flow) | The logic layer: asking "does personal data reach telemetry?" and getting checked, plain-English why trees |
| [third-party-instrument](third-party-instrument) | An outside package owning links through its `tribrach-package.toml`, and the diagnostics for missing and conflicting owners |
| [capture-schema](capture-schema) | Describing the capture format in Lean and generating `schema/capture.schema.json` from it, with the Lean checker run on the goldens |
| [dto-parking](dto-parking) | Contracts as the source of DTOs: two services and versioned messages described once, with JSON Schemas, exchanges to replay, and proofs that compose across services |
| [export-formats](export-formats) | Exporting the manifest, replay vectors and dependency graph on `lake build`, and the refresh report after an upstream change |
| [parking-postgres](parking-postgres) | The parking sessions stored in tables: proofs about the stored rows, a version 2 migration by expand and contract, crash recovery with retries, and a backfill under concurrent writes, each exported as cases a real store replays |
| [contract-impact](contract-impact) | Stable contract ids, dependency and refinement edges, and an impact report for an upstream change |
| [guardrail-lab](guardrail-lab) | Planted incidents for testing guardrails (planned) |

Golden files and conformance cases live in [`/tests`](../tests), not here.
