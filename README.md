# Tribrach

**State your system's rules once, in Lean. Check that your code follows them.**

A *tribrach* is the mount between a surveyor's tripod and the instrument on top.
It holds one exact point over the ground, and lets you swap instruments
(theodolite, prism, GPS) without losing that point. Tribrach works the same
way: one proved model of your system is the fixed point, and *instruments* for
each language or domain check that real code matches it.

> Status: pre-alpha, public. APIs and formats may change without notice.
> Tribrach is an independent project. Apps adopt
> it as an ordinary dependency (a Lake package, a Go module, a Swift package);
> it never depends on, or contains code from, any app that uses it.

## What it promises (and what it doesn't)

- **The model is proved.** Rules and operations are written in Lean, and every
  operation is proved to keep the rules.
- **The link to your code is checked.** Instruments tie Lean definitions to
  host-code symbols, keep that code pure, catch drift with stamps, replay
  generated operation sequences against the real implementation, and emit
  runtime checkers.
- It does **not** claim your Go or Swift is proved correct. It claims your code
  agrees with a proved model on everything we can generate and check, and that
  you'll hear about it when either side changes.

## What core has today

Everything below is in this repo, built by `lake build` and checked in CI.

| Area | Modules | What it does |
| --- | --- | --- |
| Models and proofs | `Model`, `Relation`, `Interleave`, `Cards` | A model is a state, its rules and its operations; each operation is proved to keep the rules, and any sequence follows. Relational contracts allow refusals, failures and several outcomes; interleaving search finds races between steps; rule cards show each rule at work against seeded bugs. |
| Links to code | `Link`, `Export`, `Package` | Lean definitions linked to host symbols, with stamps for drift. A project's exporter writes the manifest, replay vectors and dependency graph that instruments read, so instruments never read Lean. |
| Contracts and change | `Contract`, `Impact`, `Version` | Stable contract ids and revisions; when one changes, every contract that relied on it gets a proved or derived verdict with a checked why tree. `Version` gives one change in both directions, with proofs that old and new readers and writers agree. |
| Wire and schemas | `Schema`, `Pattern`, `Wire` | JSON types described once in Lean: the JSON Schema, the codecs, and pattern trees for strings all come from one description. |
| Stores | `Table`, `TableSuite`, `Conform`, `StorePlan`, `StoreDialect`, `StorePlanGen`, `StoreFacets` | A reference store for tables made from the same types (checks, keys, foreign keys, delete rules, migrations); whether a backfill's computed value passes a new column's checks for every row, with a search for rows that have none; run plans a runner executes against a real store; dialects saying how a store spells and reports them; one plan generator for every SQL store; facets of schema changes (locks, rewrites) and mappings from existing migration linters onto them. |
| Evidence and readiness | `Evidence`, `Readiness` | Every result as a claim with a level, from proved through checked, tested, observed and assumed to unknown and refuted; reports, their diffs, and owners; `lake exe tribrach-ready` reads reports against what a change needs and gives a verdict. |
| Reasoning and feedback | `Logic`, `WhyNot`, `Stratified`, `Triage` | Datalog with checked why trees and why-not answers; replaying user feedback against a model to tell code bugs from spec questions. |

Formats are versioned (`tribrach.<name>.v1`), with schemas in
[schema/](schema), goldens in [tests/](tests) and conformance cases every
instrument must pass in [tests/conformance](tests/conformance).

## Repos

| Repo | What it is |
| --- | --- |
| `tribrach` (this repo) | The Lean core: models, proofs, formats, reference semantics and conformance cases |
| [tribrach-go](https://github.com/tribrach-dev/tribrach-go) | Go instrument: `go vet` analyzer for links, purity, drift and stamps; vector and exchange replay; `tribrach-run`, which runs store plans on PostgreSQL; `tribrach-go claims`, which turns a linter's report into evidence |
| [tribrach-swift](https://github.com/tribrach-dev/tribrach-swift) | Swift instrument: SwiftSyntax analyzer and SwiftPM plugins for links, purity, drift and stamps; vector replay |
| [tribrach-data](https://github.com/tribrach-dev/tribrach-data) | What Tribrach knows about real stores, as data and no drivers: PostgreSQL 13 to 17 dialect, facets and squawk mapping, and plans made from core's cases, run in CI on every supported server |

Instruments read only core's formats and pass its conformance cases; format
changes start here. Language instruments live in their own repos because
Swift packages must sit at a repo root and Lean's package index lists one
package per repo.

## Examples

Each folder in [examples/](examples) is a self-contained, neutral project CI
builds. Good places to start:

- `counter`: the smallest model, proved;
- `dto-parking`: contracts as the source of DTOs for two services, with
  versioned messages and proofs that compose;
- `parking-postgres`: the same sessions stored in tables, with proofs about
  the stored rows, a version 2 migration by expand and contract, crash
  recovery, and a backfill under concurrent writes;
- `booking-race`: a race found by interleaving search, and the report built
  from proofs, cards and searches.

## Benchmarks

[bench/](bench) holds studies of what Tribrach changes for coding agents:
whether why-queries save effort when diagnosing bugs and over long sessions
([bench/why-queries](bench/why-queries)), writing a spec before a feature
([bench/featbench](bench/featbench)), and a policy guard for a customer-service
agent ([bench/taubench](bench/taubench)).

See [docs/architecture.md](docs/architecture.md) for the design and
[docs/roadmap.md](docs/roadmap.md) for what's next.

## Try the core

```sh
lake build
lake env lean --run tools/TableCases.lean   # one of the conformance checks
```

`examples/counter` shows the smallest model: a counter that never passes
`max`, with each operation proved and any sequence of operations proved for free
by `Tribrach.Model.run_preserves`.

## Licence

Apache-2.0, with no paid edition. See [LICENSE](LICENSE), [NOTICE](NOTICE),
[GOVERNANCE.md](GOVERNANCE.md) and [CONTRIBUTING.md](CONTRIBUTING.md)
(contributions are welcome and signed off under the DCO; open an issue before
a large change).
