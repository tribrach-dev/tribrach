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
- **Where the guarantee stops: proved on the model, checked on the code.**
  The model is an executable oracle (`Tribrach.Oracle`). CI asks it for
  fresh random cases on every run and replays them against the linked host
  functions. Where an input domain is small, the vectors cover every input
  (`Oracle.exhaustive`): a host that matches them agrees with the model on
  that whole domain, so there the tests are as strong as the proof
  (`examples/export-formats` proves its eight counter cases cover every
  valid state). Outside the domain, or for code paths the link doesn't
  cover, it is testing, not proof.

## What core has today

Everything below is in this repo, built by `lake build` and checked in CI.

| Area | Modules | What it does |
| --- | --- | --- |
| Models and proofs | `Model`, `Relation`, `Interleave`, `Cards`, `Conflicts` | A model is a state, its rules and its operations; each operation is proved to keep the rules, and any sequence follows. Relational contracts allow refusals, failures and several outcomes; interleaving search finds races between steps; rule cards show each rule at work against seeded bugs; the conflict check finds rules no outcome can satisfy together. |
| Specs | `Spec` | Requirements read from a Markdown spec (`FR-001`, acceptance scenarios), each stamped by its text; a rule records the requirements it states, so `cards --spec` and the evidence report show a requirement edited since its rule was written. The stamp is pinned by conformance cases, so a hook in any language checks drift after every edit. |
| Links to code | `Link`, `Export`, `Package`, `Oracle` | Lean definitions linked to host symbols, with stamps for drift. A project's exporter writes the manifest, replay vectors and dependency graph that instruments read, so instruments never read Lean. The oracle generates fresh random or exhaustive vectors on demand. A call graph from any language (`tribrach.calls.v1`) lets one checker confirm that every path reading guarded data applies its rule, and that every public function next to a link is bound to a rule, so replay sees it. |
| Contracts and change | `Contract`, `Impact`, `Version` | Stable contract ids and revisions; when one changes, every contract that relied on it gets a proved or derived verdict with a checked why tree. `Version` gives one change in both directions, with proofs that old and new readers and writers agree. |
| Wire and schemas | `Schema`, `Pattern`, `Wire` | JSON types described once in Lean: the JSON Schema, the codecs, and pattern trees for strings all come from one description. |
| Kernels | `Kernel` | A pure decision written as a small expression, proved equal to its Lean definition for every input and exported (`tribrach.kernel.v1`) with cases, for an instrument to print as host code and replay. The shell around it (store, locks, network) stays the host's own code. |
| Stores | `Table`, `TableSuite`, `Conform`, `FillSuite`, `StorePlan`, `StoreDialect`, `StorePlanGen`, `FillPlan`, `StoreFacets`, `Finding` | A reference store for tables made from the same types (checks, keys, foreign keys, delete rules, migrations); whether a backfill's computed value passes a new column's checks for every row, with a search for rows that have none; run plans a runner executes against a real store; dialects saying how a store spells and reports them; one plan generator for every SQL store, for table cases and for fills; facets of schema changes (locks, rewrites) and mappings from existing migration linters onto them; findings a DBA can act on, with a verdict computed from the evidence, the assumptions and a database's counts. |
| Evidence and readiness | `Evidence`, `Readiness` | Every result as a claim with a level, from proved through checked, tested, observed and assumed to unknown and refuted; reports, their diffs, and owners; `lake exe tribrach-ready` reads reports against what a change needs and gives a verdict. |
| Reasoning and feedback | `Logic`, `Stratified`, `Triage`, `TriageRaces` | Datalog with checked why trees; replaying user feedback against a model to say whether it is a bug, intended, not covered by the rules, or needs more information, with a confidence counted from the replay; `TriageRaces` also replays a report's operations at once, so a race the user hit is a bug with its shortest trace. |

Formats are versioned (`tribrach.<name>.v1`), with schemas in
[schema/](schema), goldens in [tests/](tests) and conformance cases every
instrument must pass in [tests/conformance](tests/conformance). Every pull
request also builds tribrach-go and tribrach-data against it (the
`Downstream` workflow; see [CONTRIBUTING.md](CONTRIBUTING.md)).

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
  recovery, a backfill under concurrent writes, and whether each backfill's
  value passes the new checks (proved for rows the model writes, with
  exported fill cases that declare which rows must be refused);
- `rule-conflicts`: two business rules that can't both hold (a refund
  window and "no refunds after settlement"), found from the rules before
  any code exists, and the fixed rule set that passes;
- `specpack-http`: an example spec pack (not the published one), HTTP status and retry rules from
  RFC 9110 with parameters, and a retrying client that inherits them
  through a view, declares its one override with a ticket, and stays red
  for an undeclared override, a changed one and an out-of-bounds value;
- `parking-subscriptions`: a monthly parking agreement billed through a
  bank. A renewal that reads then charges is charged twice by a retry, or
  after a cancellation or a withdrawal of consent; a locked agreement fixes
  all three, each with a generated bug story. The bank's side,
  `billing.charge`, is exported as schemas and replayable exchanges, and
  its decision as a proved kernel for printing as code;
- `booking-race`: a race found by interleaving search, and the report built
  from proofs, cards and searches;
- `account-actor`: an actor that awaits between its check and its
  withdrawal. The search finds the race, and the fixed designs are proved
  for any number of overlapping calls;
- `event-feed`: exact reproduction. The search finds the shortest
  interleaving in which a feed's consumer skips an entry, tribrach-data
  replays that schedule on PostgreSQL, and a locked counter fixes it; its
  `REPRO.md` is the bug story, generated from the search;
- `payment-retry`: a retried payment charged twice when the server checks
  the idempotency key, then inserts, and the unique key that fixes it;
- `ledger-ids`: ledger ids that skip when a rejected posting burns a
  sequence number, and the locked counter that fixes it.

Each repro is replayed on PostgreSQL 13 to 17 by tribrach-data, from the
search's exact trace.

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

## On pull requests and issues

Two actions in `actions/` meet a project where its work arrives. Both are
shell steps plus the `gh` CLI that runners ship with, and need no app or
service.

**Pull requests** (`actions/pr-check`): builds the project's evidence report
on the pull request and on its base, and compares them. It writes the job
summary, an annotation per changed claim, and one comment it keeps up to
date: each rule that lost evidence, in plain words, with the shortest
failing case and what to do, and whose approval it needs if the project has
an owners file. It fails on weaker or refuted evidence by default. With
`sides: auto`, a pull request that merges branches (two changes that each
pass alone) also gets a table of each failing claim on the base, on each
merged branch alone and together, naming which pull request brought the
rule and which changed what it runs against. With `cards:` (for example
`--spec ../specs/001-feature/spec.md --review rules.reviews.json`) the
comment also carries the cards page: a card per spec requirement.
With `upload: true` the comment is also uploaded as a workflow artifact
(`tribrach-pr-comment`, format `tribrach.pr-comment.v1`), so a
`workflow_run` job or a GitHub App can post it where the job's own token
can't, such as on a pull request from a fork.

```yaml
on: pull_request
permissions:
  contents: read
  pull-requests: write
jobs:
  tribrach:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
        with:
          fetch-depth: 0
      - uses: tribrach-dev/tribrach/actions/pr-check@<commit>
        with:
          project: path/to/lean/project   # has a `report` executable
          owners: OWNERS.json             # optional
```

**Issues** (`actions/issue-triage`): reads the report an app attached to an
issue (a fenced `tribrach-report` block, or a `json` block holding an object
with `ops`), replays it against the model, and keeps one digest comment: the
outcome (bug, intended, not covered, need info) with its counted confidence,
and for a bug the replay as a ready-made test case. A bug that only happens
when operations run at once also gets the race's steps and its fix, and with
`evidence: report` the digest lists the rules it breaks from the project's
evidence report. It labels the issue `triage:<outcome>`, `triage:<verdict>` and
`group:<trace>`, and links earlier issues with the same trace. The issue
body is untrusted: it is parsed as JSON and never run.

```yaml
on:
  issues:
    types: [opened, edited]
permissions:
  contents: read
  issues: write
jobs:
  triage:
    if: contains(github.event.issue.labels.*.name, 'feedback')
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: tribrach-dev/tribrach/actions/issue-triage@<commit>
        with:
          project: path/to/lean/project   # has a `triage` executable
          evidence: report                # optional: list the rules a bug breaks
```

**Talking to the bot** (`actions/converse`): anyone can reply to the PR
check's comment or the triage digest with a command, and the bot answers in
the thread from that check's own results:

- `/tribrach why [N]`: why the check failed, or why triage reached its
  verdict, with the shortest failing case;
- `/tribrach fix [N]`: the change that makes the rule hold again;
- `/tribrach rules`: every claim the check knows, weakest first;
- `/tribrach choose X [N]`: answer a "Which wins?" card (below);
- `/tribrach help`: the list.

**Which wins?** Some findings only a person can settle: two rules that
can't both hold in some situation (`cards conflicts --json`,
`tribrach.conflicts.v1`), or a requirement declared not a rule whose text
changed (stamp it with `notRule "FR-009" "<stamp>" "why"`; the spec check
then reports `not-a-rule-changed`). When the PR check's `cards` names a
spec, its comment adds a card for each, with lettered options derived from
the finding alone, never written by a model (`tribrach.decisions.v1`): for a
conflict where this pull request edited one side, A keep the other (revert
the edit), B the edited requirement wins (change the other and the code),
C narrow the edited one, D discuss; for a changed not-a-rule entry,
intended (record the new stamp), not intended (revert), or write a rule.
Someone with write access replies `/tribrach choose B`; the bot quotes the
option and ends its reply with a hidden choice record
(`tribrach.choice.v1`), which a tool such as the Spec Kit extension writes
into the spec. The pr-check output `decisions` counts the open cards.
With `layout: thread` (a preview), pr-check posts the check as a thread
instead of one comment: a lead with the headline and the decisions (each
option with its command, and a link to the job summary for every rule
card) and one comment per rule involved (its requirements, an edited one as
a diff, its evidence and its examples). Each is edited in place on later
pushes. When no rule lost evidence and nothing needs a choice it posts
nothing (an earlier comment is edited down to one line saying so); the job
summary still lists every card.

The check's comments end with a reminder of these, since GitHub's comment box
can't suggest them. The answers come from a hidden data block in the bot's
own comments; the action checks out and builds nothing, ignores data in
anyone else's comments, and never repeats the comment's text, so it is safe
on public repositories.

```yaml
on:
  issue_comment:
    types: [created]
permissions:
  issues: write
  pull-requests: write
jobs:
  answer:
    if: contains(github.event.comment.body, '/tribrach') && github.event.comment.user.type != 'Bot'
    runs-on: ubuntu-latest
    steps:
      - uses: tribrach-dev/tribrach/actions/converse@<commit>
```

**Regressions on main** (`actions/regression-watch`): after each push to the
default branch, compares the evidence report with a committed baseline report.
A claim that got weaker than its baseline (`fail-on`, default `weaker,refuted`)
opens one issue with what changed, the shortest failing case, the fix and the
owners. The next run updates that issue instead of opening another, and closes
it once the claim is back at its baseline level. With `reports`, a closed bug
report whose triage verdict changes opens "fixed bug ... is back". Issues are
found again by a hidden marker, so issues people opened are left alone.

```yaml
on:
  push:
    branches: [main]
permissions:
  contents: read
  issues: write
jobs:
  regressions:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: tribrach-dev/tribrach/actions/regression-watch@<commit>
        with:
          project: path/to/lean/project
          baseline: path/to/baseline-report.json   # `lake exe report --json`
          reports: path/to/reports.json            # optional: fixed bugs to keep fixed
```

Core runs the PR check on `examples/booking-race` and issue triage on its
own issues labelled `demo:triage` (the to-do model in
`examples/feedback-triage`) and `demo:triage-race` (the double charge in
`examples/payment-retry`). `actions/test.sh` runs both actions' scripts on
fixtures in CI, with a bug, a malformed report, an issue with no report, a
race (payment-retry's double charge, with its steps, fix and broken rule),
weaker and revised claims, and a merge whose rule and breaking change come
from different sides, and regression-watch opening, updating and closing
issues and spotting a fixed bug that is back, and `/tribrach` commands
answered only from the bot's own data. Core answers commands on its own
pull requests and issues (`.github/workflows/converse.yml`). `examples/event-feed/pr/comment.md` is the
comment the PR check posts on a pull request that adds a racing design.

The reusable workflow `.github/workflows/evidence-check.yml` does the same
PR check for projects that already call it.

## Licence

Apache-2.0, with no paid edition. See [LICENSE](LICENSE), [NOTICE](NOTICE),
[GOVERNANCE.md](GOVERNANCE.md) and [CONTRIBUTING.md](CONTRIBUTING.md)
(contributions are welcome and signed off under the DCO; open an issue before
a large change).
