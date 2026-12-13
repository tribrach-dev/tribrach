# Architecture

## Three layers

1. **Core (language-neutral, Lean).**
   - `Tribrach.Model`: state, invariant, operations, and the preservation
     property (`Model.Preserves`, `Model.run_preserves`).
   - `Tribrach.Link`: links from Lean definitions to host symbols, with stamps.
   - Exporters (planned): a manifest of links and stamps, test vectors
     (operation sequences with expected results) as JSON, and claim files.
   - Runner (planned): `tribrach check` runs every instrument and the
     compatibility matrix.

2. **Instruments (one per language).** Each does the same five jobs:
   1. *Link*: read `//tribrach:link <LeanName>` annotations and match them to
      the manifest.
   2. *Purity*: keep linked code in the pure subset (no I/O, clocks, globals).
   3. *Drift*: compare stamps so a change on either side fails the build.
   4. *Replay*: run exported vectors against the host implementation.
   5. *Checkers*: emit runtime invariant checks for use at launch, after
      migrations, or in tests.

3. **Packs (one per domain).** Built on instruments. The first is
   `tribrach-data` (see the roadmap for its full scope); its migration part has versioned data contracts with `forwardRead`,
   `rollbackRead`/`rollbackWrite`, `repairOnRead`, `recoveryPlan` and
   `olderWriter`, a persisted-field diff, golden records per version, and a
   rollback challenge, with small adapters per store (SwiftData, Firestore,
   SQLite). Later packs could cover UI state machines and sync merge rules.

## Package contract

Tribrach is split into four kinds of package. Each owns one set of
responsibilities, and packages only talk to each other through the core
formats.

| Kind | Owns | Must never |
| --- | --- | --- |
| **Core** (`tribrach`) | Model and link library; the formats (manifest, vectors, stamps, captures, claims, diagnostics); the rules-file generator; the `check`, `explain` and `guard` runner; the conformance suite | Know about any language or store |
| **Instrument**, one per language (`tribrach-go`, `tribrach-swift`) | Static analysis for that language (links, purity, drift, stamps, telemetry awareness and suggestions, code-shape guardrails) and its runtime (generated checkers, replay harness, telemetry hooks) | Define formats of its own, or rules about the model (language-specific code checks are its own) |
| **Pack**, one per domain (`tribrach-data`) | Domain rule shapes for the rules file, domain guardrails and its own diagnostics | Talk to a specific store directly |
| **Adapter** | Exactly one connection: a store (SwiftData, Firestore, SQLite), a capture source (GitHub pull requests, an editor) or a telemetry sink (OpenTelemetry) | Make decisions; it only translates to and from the core formats |

### Package descriptor

Every package declares what it provides in `tribrach-package.toml`:

```toml
name = "tribrach-swift"
kind = "instrument"            # core | instrument | pack | adapter
formats = { manifest = "1", vectors = "1", diagnostics = "1" }
provides = ["link", "purity", "drift", "replay", "checker", "telemetry", "guard:code-shape"]
owns-links = ["tribrach.swift"] # instrument ids whose links this package checks
diagnostics = "TRS"            # diagnostic code prefix, e.g. TRS0101
```

Descriptors use a subset of TOML: top-level `key = value` lines whose values
are strings, arrays of strings or inline tables, plus `#` comments.

### Link ownership

Every link names its owner by an **instrument id**: dot-separated, lowercase
segments that start with the publisher, such as `tribrach.go`,
`tribrach.swift` or `acme.kotlin`. Core never lists owners. Installed
packages register the ids they own under `owns-links`, and the runner
resolves each link to the package that registered its id
(`Tribrach.Package`). A third-party instrument therefore needs no change to
core; `examples/third-party-instrument` shows one.

- **Existing names.** The first manifests used a closed list: `go`, `swift`,
  `migration`. They still read and map to `tribrach.go`, `tribrach.swift` and
  `tribrach.data.migration`, with a note suggesting the id instead.
- **Migrations.** A migration written in Swift or Go is host code, so its
  links belong to that language's instrument. `tribrach.data.migration` is
  for migration files that aren't host code (for example SQL). The
  `tribrach-data` package registers it, and an adapter for the store reads
  the files, which keeps the pack free of store details.
- **Diagnostics.**
  - `TR0101`: no installed package owns an id.
  - `TR0102`: two packages register the same id.
  - `TR0103`: a descriptor is malformed or names an invalid id.

  Each says which package or link is involved and what to do about it.

- Diagnostic prefixes keep codes from colliding: `TR` core, `TRG` Go,
  `TRS` Swift, `TRD` data. Adapters use their pack's or instrument's prefix.
- `tribrach check` reads the descriptors and reports gaps, for example links
  in Swift with no Swift instrument installed, or the data pack without an
  adapter for the store in use.
- Each package runs the core conformance suite for every format version it
  declares.

### Where new work goes

- A new language is an instrument.
- A new store, capture source or telemetry sink is an adapter.
- A new kind of rule or guardrail is a pack (or an addition to one).
- The core changes only when a format changes, which needs an issue first
  (see GOVERNANCE.md).

## Shared formats

`Tribrach.Export` writes the files instruments read; instruments never read
Lean. Example: `examples/export-formats`. Instruments prove they read the
formats the same way by passing `tests/conformance` (see its README);
`tools/conformance.py` is the reference implementation.

- **Manifest** (`tribrach.manifest.v1`, `schema/manifest.schema.json`): one
  entry per link with the Lean name, owner id, host symbol and stamp. Built
  with `lean% Name`, which gives the name and its stamp.
- **Stamps:** `stamp% Name` hashes the definition and every project
  constant it uses, followed across files, as 16 hex digits. The toolchain,
  Tribrach and common libraries are referred to by name only. So a change
  anywhere upstream in the project moves the stamps of everything
  downstream. Stamps are stable for one toolchain, so a toolchain bump
  re-stamps on purpose. On the host side the stamp sits next to the symbol it
  covers (`//tribrach:stamp`), never in a shared file, so stamping one target
  can't disturb another.
- **Vectors** (`tribrach.vectors.v1`, `schema/vectors.schema.json`): cases
  with a start state, operations as `{"op": name, ...}` objects, and the state
  after every step. `Model.trace` produces them and `Model.trace_preserves`
  proves every expected state keeps the model's rules.
  `Tribrach.Oracle` makes more on demand: `random` draws cases from a seed
  (CI passes its run id, so every run asks new questions and a failure
  replays with its seed) and `exhaustive` gives one case per state and
  operation of a small domain. `exhaustive_covers` and `exhaustive_trace`
  prove that a host matching every exhaustive case computes the model's
  step on the whole domain; when the domain holds every valid state, the
  tests are as strong as the proof there.
- **Annotations:** `//tribrach:link <LeanName>`, `//tribrach:pure`,
  `//tribrach:stamp <hex>`, `//tribrach:step <lock|read|write|unlock>` (a
  host function that performs one step of a kernel's shell),
  `//tribrach:guard <LeanName>` and `//tribrach:exempt <LeanName>` (below);
  one grammar for every language, read from the text after its line-comment
  marker (`//` in Go, Swift, TypeScript and Rust; `#` in Python), with no
  space after the marker, like `//go:` directives.
- **One rule, every path:** a rule is often applied by one shared host
  predicate, and a bug is a path that reads the data without it (a second
  endpoint, a search route, a stream). Marking the function that returns
  the governed data `//tribrach:guard X` asks an instrument to check, at
  build time, that every function calling it directly also reaches a
  function linked to `X`, directly or through the host functions it calls
  (or is linked to `X`, is a guarded wrapper whose own callers are then
  checked, or is marked `//tribrach:exempt X`, which the instrument lists).
  Only static calls count; order, data flow, interfaces and function
  values are not followed, so this finds a forgotten path, not a misused
  predicate.
  `tests/conformance/guards.json` holds the cases.
- **Call graphs** (`tribrach.calls.v1`, `schema/calls.schema.json`): so the
  every-path check works in any language, an extractor per language writes
  each function's id, the `tribrach:` comments above it and its direct
  callees, plus the calls it couldn't resolve. Extractors only read source;
  one checker reads the file and gives the `guards.json` findings, plus
  `duplicate-id`, `bad-annotation` and `not-followed` (an unguarded path
  with unresolved calls, one of which may be the check).
- **Every public function is bound:** replay only runs the functions a
  link names, so a new public function that computes the same thing its own
  way passes replay unseen. When the extractor reports which functions are
  public, a file holding a linked function must link or exempt every public
  function in it, or the checker reports `unbound-public`. Calling the
  linked function doesn't count: a function that calls it and then changes
  the result is still unbound, because only a linked function's values are
  replayed.
  `tests/conformance/calls.json` holds the cases. Go's tribrach-vet sees the
  whole program itself and keeps its own codes.
- **Export on build:** `#tribrach_export bundle` writes the files while Lean
  compiles the module holding it. Lake recompiles that module whenever
  anything it imports changes, so `lake build` keeps the exported files
  current. CI re-exports and fails if the committed files differ.
- **Graph** (`tribrach.graph.v1`, committed): every project constant behind
  the links, with its own hash and what it uses. It is the invalidation
  graph from Lean definitions to links to host symbols.
- **Refresh** (`tribrach.refresh.v1`, a build output): what changed since
  the committed graph and manifest. For each instrument it lists the links
  to re-check, with the upstream definitions that caused it, for people and
  CI comments. Instruments report the drift themselves; the refresh report
  explains it in one place.
- **Schemas** (`Tribrach.Schema`): a JSON document type described once in
  Lean, as a shape (`Ty`: booleans, bounded integers, strings with lengths
  and patterns, constants, enums, arrays, closed objects) plus rules the
  shape can't say. From it come a JSON Schema (draft 2020-12) for other tools
  and a checker in Lean (`Schema.accepts`). Rules appear in the schema under
  `x-tribrach` by Lean name and stamp. String patterns come from a closed
  list (`Pat`). Each is a pattern tree (`Tribrach.Re`: literals, character
  sets, sequences, choices, repeats, and `without` for the two refusals
  `relPath` needs); the schema's regex and the Lean checker are both read off
  the tree. `tests/conformance/patterns.json` carries the trees, so an
  instrument runs one generic matcher instead of a checker per pattern, and
  an adapter can render a pattern in its own dialect (a database `CHECK`, say)
  instead of trusting a regex dialect. A fuzz run keeps Lean, the reference
  tree matcher and the regexes in step.
  `#tribrach_write files` writes the schema on build, like
  `#tribrach_export`. `schema/capture.schema.json` is generated this way
  (example: `examples/capture-schema`); the other schemas are still written
  by hand.
- **Wire codecs** (`Tribrach.Wire`): a `Codec` puts a message's schema
  shape, writer and reader side by side, built field by field (`Obj`) and
  case by case (`Codec.tagged`), so a message is described once. Every
  decoder checks the shape before reading, so it accepts what the schema
  accepts. The wire mapping lives here, not in the model: money and 64-bit
  ids as decimal strings (`Ty.decimal`, bounds under `x-tribrach`), RFC 3339
  instants read at any offset and written in UTC, and optional fields left
  out rather than `null`. Example: `examples/dto-parking`.
  `tests/conformance/wire.json`, written by `tools/WireCases.lean` from the
  codecs themselves, pins how each primitive reads JSON text and writes it
  back, so instruments' readers can be checked one primitive at a time.
  Whole numbers, as JSON numbers or decimal strings, are signed 64-bit
  whatever their bounds, so every instrument can hold them; integer schemas
  say `"format": "int64"`.
- **Versions** (`Tribrach.Version`): one revision of a type to the next,
  with `upgrade`, a required `downgrade?` and two proofs: every old value
  comes back unchanged (`forward`), and whatever downgrades upgrades back to
  itself (`backRead`). `OneWay` is the explicit opt-out. Versions chain
  (`Version.comp`); `Serves` states that a service at the new revision
  answers old clients as the old service did, and `Serves.rollback` derives
  that rolling back is safe. `ReadsOrRefuses` covers a new client and an
  old server: the old reader takes from a new message exactly what the new
  reader takes, downgraded, and refuses the rest, never misreading it.
  Closed objects make this hold on the wire: an object reader refuses any
  key it doesn't name (`Obj.codec_refuses_unknown`). `Revision.ofVersion` writes the contract
  history record (kind `extend both`, evidence `checked`) from the version
  itself. Example: `examples/dto-parking` (`Meters.requestVersion`).
- **Exchanges** (`tribrach.exchanges.v1`, `schema/exchanges.schema.json`):
  requests a service handled, what it was given besides the request (clock,
  ids, stubbed answers), the calls it made with their answers, and the
  status and response. Hosts replay them against their handlers.
- **Version cases** (`tribrach.versions.v1`, `schema/versions.schema.json`):
  what a `Tribrach.Version` means for one message on the wire. Each case is
  a message as the new revision writes it and the same value as the old
  revision writes it, or `null` when the old revision can't hold it. Hosts
  check that the new reader turns the old message into the new one, that
  the old reader turns the new one into the old one, and that the old
  reader refuses a message with no old form. Written by
  `Wire.versionsFile` from `Wire.versionCases`.
- **Kernels** (`tribrach.kernel.v1`, `schema/kernel.schema.json`): a pure
  decision (`Tribrach.Kernel`) as a small typed expression over records,
  enums, tagged unions and optionals: field access, scalar `eq`, `and`,
  `not`, `if`, case tests (`is`), `val` of a `some`, and constructors. No
  loops, recursion or arithmetic. A project proves
  `eval env body = encode (model inputs)` for every input and exports the
  types, parameters, result, body and cases computed from the model. An
  instrument prints the body as host code (refusing a kernel
  `Kernel.typeErrors` rejects) and replays the cases against what it
  printed, so the printer is tested though not proved. Everything around
  the decision (reads, locks, transactions, the network) is the host's
  shell. A kernel may also export its `shell`: the order the host must
  call its steps in (`lock`, `read`, `decide`, `write`, `unlock`) and the
  Lean race search or proof that shows the order is safe, for an
  instrument to check in host code at build time: host functions marked
  `//tribrach:step` must be called around the printed kernel in that
  order. Core never prints host
  code. `tests/conformance/kernels.json` (`tools/KernelCases.lean`) holds
  kernels using every form, and malformed ones an instrument must refuse.
  Example: `examples/parking-subscriptions` (`BillingKernel.lean`).
- **Claims** (planned next): which properties are proved, which are tested,
  and by what.

Value conventions for states and operations, so every host reads them the
same way:

- Prefer integers in fixed units (per-mille, basis points, microdegrees) to
  floats.
- Integers beyond ±2^53 (hashes, 64-bit ids) are written as decimal strings.
- Enumerations are strings naming the case; absent optionals are `null`.
- Lists are written in the model's order. If the host's order differs, the
  model should define a canonical order and the codec should sort by it.
- `Nat` subtraction truncates at zero; a host using signed integers must
  match that explicitly.

## Contract identity and dependencies

Links point at Lean names and carry stamps, which show that something changed
but not what else needs review. `Tribrach.Contract` adds the missing pieces
(example: `examples/contract-impact`):

- **Stable ids.** Each contract has a `ContractId` (`shipping.orders`) that
  survives renaming the Lean definition. A **revision** counts accepted
  changes in meaning; the stamp still catches every change.
- **Typed edges.**
  - `dependsOn` means the downstream contract uses the upstream's
    guarantees, so those uses must be re-checked.
  - `refines` means everything the downstream allows, the upstream allows,
    so the refinement must be re-established.

  Each edge records the upstream revision it was established against. Edges
  must form a DAG. The checks are `TR0201` (missing contract), `TR0202`
  (cycle) and `TR0203` (reliance on a revision that doesn't exist yet).
- **Revision records.** Each accepted revision records what kind of change
  it was and how well that is known:
  - *Kind:* `refine`, `extend` with a direction (`backward`, `forward` or
    `both`), `breaking` or `deprecate`. A record with no kind is
    unclassified. A rename keeps the id and needs no revision.
  - *Evidence, weakest first:* `refuted`, `structural`, `declared`,
    `tested`, `checked`.
  - *Optional:* a migration reference, and the stamp the record was made
    against. A stale record (`TR0205`) is ignored.

  A refutation beats any claim about the same revision (`TR0204`). Over a
  range of revisions, the weakest step decides.
- **Proved or derived impact.** `Tribrach.Impact` turns the records and
  edges into facts for the logic layer and derives one verdict per
  dependent, with a why tree that `Why.check` re-verifies.
  - A **proved** verdict comes from a rule backed by a theorem. Today that is
    `Model.carry_over`: a checked refinement keeps every guarantee a
    `dependsOn` dependent used, and the example states it as a corollary
    per edge.
  - Every other rule is **policy** and can only ask for more work: review,
    confirm a claim, re-prove, or move off a deprecated revision.
  - A clearing rule without a theorem is reported (`TR0206`).
    `cleared_only_by_backed` proves that, otherwise, a checked proved
    verdict always comes from a backed rule.
  - Where proof and policy meet on one edge, the proof decides and the
    disagreement is reported (`TR0207`).

**Effect on formats.** This is a format change, so it ships as new major
versions.

- *Manifest v2:* each entry gains `contract` (the id) and `revision`. Links
  refer to the contract id; the Lean name stays as information. A v1
  manifest is read by using the Lean name as the id, with a warning
  suggesting a real id.
- *Claims v2:* a claim records `id@revision` for the contract it is about
  and for each dependency it relied on, so a claim made against an older
  revision is visibly stale.
- *Revision records* (the `history` of the graph) are a new file next to the
  manifest, one entry per accepted revision, with its compatibility and
  evidence.

## Evidence and reports

Every report uses one vocabulary, weakest to strongest: `refuted` (a
counterexample or failed check), `unknown`, `assumed` (stated, not
established), `observed` (measured in a running system), `tested` (cases
passed), `checked` (every case of a stated finite scope) and `proved` (a
Lean theorem). Contract records keep their own words, mapped by
`Level.ofCompat`: `checked` is `proved`, `declared` is `assumed`,
`structural` is `unknown`.

`Tribrach.Evidence` combines evidence in two ways, both proved never to
strengthen a claim. For several pieces of evidence for one claim, a
refutation wins and otherwise the strongest counts, and the result is
always one of the pieces (`best_mem`, `best_refuted`). For a claim that
needs several others, the weakest decides (`all_le`). `Claim.ofProof`
takes the proof term itself, so a `proved` claim can't exist without one.

A `Report` is sections of claims. `Report.main` prints Markdown for a pull
request (a job summary or one comment) and `tribrach.evidence.v1` JSON.
`ofCards` and `ofRaces` turn rule cards and interleaving searches into
claims. A claim can name its contract (`Claim.about`, or
`Claim.ofRevision` from a revision record, which is `unknown` when stale),
with the revision and stamp; `Claim.key` matches claims across reports by
contract id, or by section and subject (`TR0601` when two share a key).
Printed reports carry `provenance`: the commit (`--commit` or `GITHUB_SHA`),
the pinned core revision from `lake-manifest.json`, the Lean version and
`--tool name=version`. Reports kept in the repository leave it out. The format is
`schema/evidence.schema.json`; `tools/check_captures.py REPORT.json` also
checks the two rules a schema can't say (the overall level is the weakest
claim's, and keys are unique), and `tests/conformance/evidence.json`
(written by `tools/EvidenceCases.lean`) records how levels combine,
claims are keyed and reports compare.

`lake exe report diff BASE.json HEAD.json` compares a pull request's report
with its base branch's (`Evidence.diff`, `tribrach.evidence-diff.v1` with
`--json`, schema `schema/evidence-diff.schema.json`). Each changed claim is
`refuted` (newly), `weaker` or `stronger` by level, `revised` (the
contract's revision or stamp changed), `removed` or `added`. A claim that
only gained (or lost) a contract id is `keyed`: a claim only in the base
and one only in the head that share section and subject
(`Claim.plainKey`), when one of them has no contract, are one entry under
the head key with `previous` set to the base key, plus any change of level.
So adopting contract ids doesn't read as every claim removed and added. A
claim that moves from one contract to another is still removed and added.
Rule cards and interleaving variants can name a contract (`Cards.Rule` and
`Steps` have an optional `contract`), and `ofCards` and `ofRaces` then tie
their claims to it.
A new claim that is refuted is `refuted` as well as `added`, so a pull
request can't bring in a counterexample unnoticed.
`diff_reports_weaker` proves that every shared claim that got weaker has an
entry saying so. `--comment` writes the pull request comment
(`renderComment`): for each change an owner should approve, the claim in
plain words, what changed, the shortest failing case (its `trace`), and
what to do: the claim's `fix` when a refutation has one (`Steps.fix` for a
racing design), otherwise advice for the kind of change. Lean names stay
out of it. `.github/workflows/evidence-check.yml` runs all of this on a
pull request as a reusable workflow. `--fail-on weaker,refuted` makes it exit 1, so CI decides
what blocks.

An owners file (`tribrach.owners.v1`, `schema/owners.schema.json`) says who
owns which contracts: each rule matches a contract id, a prefix ending in
`*`, or `*` for everything, and the last match wins (`ownersOf_last`). With
`--owners FILE` the diff names each entry's owners and lists in `approvals`
the owners of every claim that got weaker, was refuted or removed, or whose
contract was revised. A `keyed` entry alone asks no one. Core only says who owns what; requiring their approval
is the host's job. Example: `examples/booking-race` (`lake exe report`,
[REPORT.md](../examples/booking-race/REPORT.md)).

### Readiness

A report says what is known; a deployment decision also needs to know
what must hold, and how strongly. A readiness spec
(`tribrach.readiness-spec.v1`, `schema/readiness-spec.schema.json`) lists a
change's obligations. Each has a kind (`safety`, `compatibility`,
`recovery`, `liveness` or `operations`, reported apart), names the claims
that discharge it by `Claim.key` (a key no claim has also finds a claim
with a contract by its section and subject, so a spec written before
claims gained contract ids keeps working), says the weakest level it accepts
(`needs`), and is mandatory unless it says otherwise.

`lake exe tribrach-ready SPEC.json REPORT.json…` (`Tribrach.Readiness`)
reads the obligations against any number of evidence reports, for example
core's model report beside an adapter's store run and a deployment
preflight. A key is taken from the first report that has it. Each
obligation is:

- `blocked` when one of its claims is refuted (`refuted_blocks`);
- `unresolved` when a claim is missing (`missing_unresolved`), it lists
  none, or its weakest claim is below `needs`;
- `met-assuming` when it is met but rests on an `assumed` claim;
- `met` otherwise.

Its level is its weakest claim's, never better (`Obligation.level_le`), so
a passing test beside an unknown liveness claim leaves the obligation
unknown. The verdict is `not-ready` when a mandatory obligation is blocked
or unresolved (`not_ready_of_open`), `ready-assuming` when one is met only
by assumption, and `ready` exactly when every mandatory one is met
(`ready_iff`). Every assumed claim in the reports is listed, used or not.
Each finding keeps its source (a theorem, a test run with its scope, a
measurement), its report, and that report's provenance. Counterexample
traces of refuted claims are printed in full.

The output is Markdown, or `tribrach.readiness.v1` with `--json`
(`schema/readiness.schema.json`; `tools/check_captures.py` also checks that
statuses, levels, the verdict and the reasons follow from the claims
listed). It exits 0 when ready, 1 when not, and with `--strict` also 1 when
ready only by assumption. `tests/conformance/readiness.json` (written by
`tools/ReadinessCases.lean`) holds specs, reports and the assessment for
each, with a Python reference in `tools/conformance.py`. Errors: `TR0701`
(a spec that can't be read), `TR0702` (no reports).

## Tables and store adapters

`Tribrach.Table` is the contract between the core and store adapters. It
holds no database code.

- **Tables from types.** `Table.ofTy` turns an object `Ty` into columns and
  named checks. Required fields are not null. A `decimal` (money) is an
  integer column, an instant is integer seconds in UTC, and nested values
  are a JSON column whose shape is one check. Keys are declared alongside:
  a primary key, unique keys, and foreign keys with a delete rule
  (`restrict`, `cascade`, `setNull`). `Table.issues` reports bad keys
  (`TR0501` to `TR0505`).
- **Capabilities.** An adapter declares what its store enforces
  (`Capability`, with patterns named one by one). `split` sends every other
  check to the app's decoders, and `split_iff` proves that the two halves
  together accept exactly the rows the table accepts.
- **Behaviour.** `Db.insert` and `Db.delete` are the reference semantics
  for checks, keys and delete rules. `tests/conformance/tables.json`
  (written by `tools/TableCases.lean`) records them on neutral tables; an
  adapter creates the tables in a real store and must reach the same rows
  or refuse the same step for the same reason. Before writing, the tool
  checks that every row's table checks agree with the object type's own
  `Ty.check`, so store rules and wire rules can't drift apart.
- **Migrations.** `Db.migrate` moves a store to new tables: each kept row
  is projected onto the new columns (new ones null, dropped ones gone),
  dropped tables' rows go, and every row is inserted again in table order,
  so a migration is refused for exactly the reason an insert would be (a
  column made required while a row has it null, a new unique key two rows
  share). A `migrate` step names a version from `tables.json`'s
  `versions`; later steps use its tables (`runStepsIn`).

Adapters for particular stores live in `tribrach-data`. Example:
`examples/parking-postgres` stores the DTO example's parking sessions,
proves the stored rows keep the business invariants
(`Parking.Store.persist_preserves`), and exports model and constraint cases
in the `tables.json` format for an adapter to replay.

**Facets and linters.** `Tribrach.StoreFacets` names the operational
properties of a schema change (`tribrach.store-facets.v1`): whether it
rewrites a table, the lock it takes, whether a constraint is validated in
place, whether an index builds online, with the safer form when there is
one. A keyword catalog gives facet values per statement when no database is
at hand. Linter mappings say where a migration linter's report keeps each
finding and which facets its rules are about, so `Linter.claims` turns the
linter a project already runs into evidence: a claim per facet and file,
refuted by a finding (`claimFor_refuted_iff`), tested otherwise. Core holds
the format and neutral cases; facet content and real tools' mappings live
in `tribrach-data`, and importers live in the instruments.
**Run plans.** `Tribrach.StorePlan` is the format a runner executes against
a real store (`tribrach.store-plan.v1`). A plan names the store, dialect
and server versions, a setup script, and cases. Each case lists its
sessions and steps; a step runs SQL with parameters, waits on a session,
begins, commits or rolls back, or asks a probe (`locks`, `rewrite`,
`invalidIndexes`), and says what must happen: `ok`, a refusal (core's
reason plus the code and constraint the store reports), `blocks` within a
time, rows, or a value. There are no loops or branches, so any language
can run a plan. A runner writes what it saw (`tribrach.store-run.v1`).
`Plan.outcomes` compares the two, stopping a case at its first difference,
and `Plan.evidence` turns that into a claim: `refuted` if any case differs,
`tested` if every case agrees, otherwise `unknown` (`claim_refuted_iff`,
`claim_tested_iff`). Plans themselves are written by data packs; runners
live in the language instruments.
**Dialects.** `Tribrach.StoreDialect` says how one store spells tables, as
data (`tribrach.store-dialect.v1`): a type per column kind, statement
templates with `{key}` placeholders, quoting, constraint names, the
expression for each check kind the store enforces natively, error codes
mapped to core's refusal reasons, and the query for each run-plan probe.
`render` turns tables into setup SQL, the names a store will report, and the
checks left to the app; `plan_iff` proves the store's and the app's checks
together accept exactly the table's rows. `refusal` reads a store's code and
constraint name back as core's refusal. `planOf` (`Tribrach.StorePlanGen`)
is the one plan generator every SQL store shares: it turns table cases, such
as the suite in `Tribrach.TableSuite`, into a run plan whose expectations
come from core's reference store, with the code and constraint the dialect
says the store reports for each refusal. Dialects don't render `migrate`
steps yet, so `planOf` refuses a case with one; `TableSuite.cases` leaves
the migration cases (`migrateCases`) out. Core holds the format, the renderer
and neutral cases; real stores' dialects live in `tribrach-data`.

`Tribrach.Conform` asks whether a backfill is possible at all. A `Fill`
sets a column from an integer `Expr` over the row's other columns (SQL's
truncating division, `null` in gives `null` out). `Conforms old new fill`
says every row the old table's checks accept passes the new table's checks
once filled; `ConformsOn P` restricts it to rows with property `P`, such as
the rows a model can write. `conformsOn_of_column` reduces it to a statement
about the expression's value when the new table only adds checks on the
filled column. `Fill.search` tries the read columns' boundary values for a
row the old table accepts and the new one refuses once filled; a row it
finds is a counterexample, and finding none is `checked`. A failing row's
count in a real store is a query the store runs; the expression and checks
are what a dialect renders it from (#75, #77). `tribrach.fill-cases.v1`
(`fillCasesFile`, `schema/fill-cases.schema.json`) writes fills with named
rows and their outcomes: old table's verdict, the value, the new table's
verdict. Each case declares what it's for (`Expect.accepts`, or `Expect.refuses` with the exact check ids), and `fillSetsProblems` fails the build when the computed outcome doesn't meet it, so a case meant to fail can't start passing by regenerating the file. `tests/conformance/fill.json` holds neutral cases; an example
exports its own, so a change to the model, tables or expression shows up as
a changed file, and a store can run the same rows.

`fillPlanOf` (`Tribrach.FillPlan`) turns fill sets, such as the neutral
ones in `Tribrach.FillSuite`, into a run plan, using the dialect's optional
`fills` templates: per case, insert the row into the old table (created
without foreign keys), add the new column bare, run the fill as one UPDATE,
read the value back (it must be `Expr.eval`'s), then add the new column's
checks one at a time until the first the value fails, which the store must
refuse with the code and constraint the dialect reports. A dialect's
expression templates are its claim that the store computes `Expr.eval`
(nulls propagate through `max` and `min`, division truncates); the value
read back is where a real server confirms or refutes it.

### Findings

`Tribrach.Finding` (`tribrach.findings.v1`, `schema/findings.schema.json`)
is what a DBA reads before a schema change: one record per thing to look
at, either `rows` (a backfill some stored rows can't take) or `statement`
(a statement a linter flags for a lock or rewrite). A finding gives its
location (a column, or a file and line), the evidence that the change is
fine and its source, the evidence `without` its assumptions, an example
row, read-only `count` and `sample` queries (rendered by a dialect's
`counts` templates through `StoreDialect.countQueries`), remedies with
their own evidence and SQL, and assumptions a person confirms or rejects.

A finding is static. A database's counts live in
`tribrach.finding-counts.v1` (`schema/finding-counts.schema.json`), so the
same findings read against staging and production. The verdict is computed
by `verdictOf`, never chosen by a writer: failing rows in a count make a
`rows` finding `blocked`; a rejected assumption leaves the evidence
`without` it; refuted evidence is never `safe` and needs a count to be
more than `unknown` for rows; tested, checked or proved is `safe` once no
assumption is unconfirmed. `verdict_safe_iff`, `verdict_ne_safe_of_refuted`
and `verdict_blocked_of_failing` pin it down. `StoreFacets.Linter.findings`
turns a linter's report into statement findings (`findingOf_not_safe`).
When a dialect has `counts`, `fillPlanOf` also runs each case's count and
sample queries before the change, so a store run checks that the queries
count exactly the rows core's new table refuses. Writers for other tools
(SARIF, catalog assertions) belong to the instruments and only translate.

## Logic layer

`Tribrach.Logic` is a small Datalog engine with "unless" (negated) atoms.
The engine is untrusted: each answer carries a why tree, and `Why.check`, a
much smaller checker proved sound by `Why.check_sound`, re-verifies it.

- **One stage.** `saturate` runs every rule together, so an "unless" may
  only use given predicates. Over a derived predicate it would be read
  before that predicate is complete; `saturate` reports this as `TR0302`
  in `Result.issues`, along with unsafe rules (`TR0301`) and repeated rule
  names (`TR0304`).
- **Strata.** `Tribrach.Stratified` splits rules so that every predicate an
  "unless" uses is derived entirely in a lower stratum, and `run` saturates
  each stratum on top of the one below. A cycle through negation has no
  strata and is refused (`TR0303`). `Run.check` re-checks every stratum's
  trees and also that each stratum is closed under its rules, so the engine
  missed nothing. `Run.check_iff` proves that a checked run holds exactly
  the facts of the stratified program (`Perfect`), so "unless p" in a
  checked run means "p does not follow from the strata below".
- **Why trees across strata.** `Run.why?` replaces each leaf that a lower
  stratum derived with that stratum's tree, so a full tree ends at given
  facts. `Run.explain` reads an "unless" over a derived predicate as
  "nothing derives ...".

## Feedback triage

`Tribrach.Triage` replays a user's feedback report against a model and sorts
it into one of seven verdicts: `malformed`, `version-mismatch`, `model-gap`,
`code-bug`, `expectation-mismatch`, `cannot-reproduce` or
`race-not-modelled`. Each verdict also has a plain outcome for the people
who read it: `bug` (code-bug), `intended` (expectation-mismatch),
`not-covered` (model-gap and race-not-modelled) or `need-info` (the other
three). Confidence is counted, not guessed: each result lists the signals
behind it (operations replayed, rules broken, places the app differs from the
replay, an expectation given, reports with the same trace, and so on) with
their counts. `need-info` is always low; otherwise three or more signals are
high, two medium, fewer low.

A one-at-a-time replay can't explain a report whose operations raced. With
`Tribrach.TriageRaces`, a project that has ways of running
(`Cards.Concurrency`) gives triage a second look: for a report that replays
as cannot-reproduce or code-bug, it searches every interleaving of the
report's operations from the report's start, on each way of running. If an
interleaving ends in the state the user saw, or breaks a rule the user's
state breaks too, the report is a code bug that **reproduces when run at
once**: the result's `atOnce` gives the way of running, the shortest trace
and its fix, and `reproduces-at-once` counts as a signal. Example:
`examples/payment-retry` (`lake exe triage`).

A report can mark its operations `overlapping`: they were in flight
together, so their order isn't known. Triage then accepts any order of them,
one at a time, and an expectation that differs is a question about the
order, not a bug. If no order reaches what the app showed (or the state
breaks a rule) and no way of running reproduces it, the verdict is
`race-not-modelled`: the code reached a state its model can't, even
interleaved. The model needs a look before the code: the code may pause
where the model doesn't, so a step needs splitting at that pause. This is
how a race the model was too coarse to see comes back as a request to fix
the model. Example: `examples/account-actor` (`lake exe triage --shipped
shipped.json`, against the one design the code claims).

A project supplies a `Subject` for its `Model`:

- the model version;
- how states and operations are read from and written to JSON;
- an executable rule check, `broken`, with a proof (`sound`) that a state it
  passes keeps the model's invariant.

The report format, the replay, the gap detection and a ready-made `main`
(`Triage.runFile`) are shared. Gaps are found without project code:

- an operation the subject doesn't decode is a gap;
- so is any state key that doesn't survive reading and writing back, named
  by path (`observed[0].pinned`).

Example: `examples/feedback-triage`.

**Plumbing to feedback services.** The core only speaks two JSON formats:

- `tribrach.report.v1`, the report envelope (`schema/report.schema.json`). It
  says where the report came from (service, ticket id), the app version, the
  model version and stamp, and the privacy labels the user saw.
- `tribrach.triage.v1`, one result per report from `triage --json`
  (`schema/triage.schema.json`). It gives the verdict, the outcome, the
  confidence and its signals, the reason and evidence (a code bug lists
  every rule the app's state breaks, each name in quotes, one per line of
  evidence; a model gap lists each missing piece), the source passed through, and a `group` key shared by duplicate reports.

Adapters for particular services, and the routing of verdicts to issue
trackers, product boards and replies, live outside the core. A routing file
names the environment variable for each token, never the token itself.
`examples/feedback-sources` shows offline stubs; live connectors belong in a
separate repository, like the instruments.

## Rule cards

`Tribrach.Cards` turns a model's rules into a page someone who doesn't read
Lean can check. A project supplies a `Setup` for its `Model`:

- the operations to search, a start state and a depth bound;
- how states and operations are shown, and a finite set of outcomes
  (including broken states) to try when asking whether a rule can say no;
- its rules (`applies`, `holds`), seeded bugs, "Did you know?" questions
  (each with its own memo) and finding fixtures;
- optionally, the page's project-specific wording (`Text`).

The library searches every state reachable in up to `depth` operations,
builds a card per rule (allowed examples, the first example per seeded bug
it catches, a rejection witness), and answers questions with a tabled
breadth-first search, so a "no" over all reachable situations is complete.
Findings keep the split between vacuity and mutation coverage:

- a model violation, a rule that never applies and a rule that never says no
  fail the build;
- a rule no seeded bug breaks is a coverage finding about the bug list and
  is only reported.

**Review without Lean.** A card is what a person approves: the rule's
sentence and the examples the search found. `cards --review REVIEWS.json`
renders a review page, with each card's status against a reviews file
(`tribrach.rule-reviews.v1`, `schema/rule-reviews.schema.json`): approved,
stale (approved at an older stamp), edit requested (new wording proposed,
so the rule has to change), or not reviewed. A card's stamp is a hash of
its sentence and examples, so an approval covers exactly what the reviewer
saw. `--require-approved` exits 1 unless every card is approved at its
current stamp. Example: `examples/rule-cards` (REVIEW.md).

**Rules from a spec.** `Tribrach.Spec` reads requirements from a Markdown
spec (bold ids such as `- **FR-001**: …` or `- **FR-010c**: …`, and acceptance scenarios under
`User Story N` as `USN-ASk`) and stamps each one's text: FNV-1a 64 over
the text with whitespace runs made one space. A rule records the
requirements it states with those stamps (`requirements := [req "FR-001"
"…"]`), and a setup may declare requirements that aren't rules, with why.
`cards --spec SPEC.md` shows each requirement with its rules, their
examples and review status, and its status: current, drifted (edited since
its rule was written), uncovered, unclear (an open question in the text)
or not a rule; `--require-current` exits 1 unless all are current or not
rules (`TR0721`-`TR0723`), and `--json` writes `tribrach.spec-check.v1`.
`Evidence.ofSpec` gives a claim per requirement, so a pull request that
edits one without its rule shows as weaker evidence. The reader and stamp
are simple on purpose: `tests/conformance/spec.json` pins them down, so a
hook in any language can check drift after every edit without a build.
Example: `examples/rule-cards` (SPEC.md, SPEC-CHECK.md).

**Spec changes need a ticket.** Spec changes enter only through a work
item: a triaged issue or a new feature. So whether an edit to a
requirement was meant is a lookup, not a guess. The entry that states the
requirement at its new text records the ticket, as `scheme:id` for any
tracker (`gh:#123`, `gh:owner/repo#123`, `jira:ABC-12`, `linear:ENG-4`, a
link), which the build never looks up or interprets; resolving a scheme
belongs to the host that shows the finding. An id with no scheme
authorises nothing (`TR0730`). For an edit, the entry also records the
stamp of the text it replaced:
`req "FR-002" "<new stamp>" (was := "<old stamp>") (ticket := "gh:#7")`
(`notRule` takes the same two fields). Everything else is computed.
`cards --spec SPEC.md --base BASE.md` compares the spec with the base
branch's copy and runs `Tribrach.Tickets`, a Datalog program on
`Tribrach.Logic`: a change no entry names a ticket for is `unauthorised`
(`TR0724`); a ticketed edit with no `was` is `unanchored` (`TR0725`); one
whose `was` isn't the base's text is `stale` (`TR0726`), which makes `was`
a compare-and-swap with git as the lock, so agents working in parallel
retry rather than overwrite; and with `--conflicts` (the output of `cards
conflicts --json`), a ticket that changed one side of a rule conflict but
doesn't cover the other is `incomplete` (`TR0727`). The run passes
`Run.check` before anything is reported, and every finding carries its why
tree. `--require-ticket` exits 1 on any finding; `--json` adds `tickets`
(`tribrach.tickets.v1`). The gate's predicates are declared with their
arity (`Tickets.signature`) and the rules are checked against it, so a
misspelled predicate can't make it silently pass. Removed requirements and
owners are not checked yet. Example: `examples/rule-conflicts` (SPEC.md and
its fixed and window edits).

**Interleavings.** `Tribrach.Interleave` splits each operation into steps
over the shared state and the operation's local state (`Steps`). From every
reachable state it starts two to `width` operations together and tries
every interleaving, visiting each situation once. It reports a shortest
trace that breaks an invariant, ends in a state no one-at-a-time order
gives (not serialisable), doesn't finish, or gets stuck with every running
operation waiting (a deadlock). A step can wait (`Steps.waits`), as a
statement waits for a row lock another transaction holds: the search
doesn't run it until the state lets it, and waiting costs no steps. A fix
such as a conditional write or a lock is another `Steps`, so the same
search shows it closes the race. A "no" is complete within the bound, and
reported as checked, not proved. For an invariant, a proof can remove the
bound: `Steps.Preserves` says every step keeps it from any state where it
holds, and `Steps.interleaves_preserve` gives every interleaving of any
number of operations. `Model.Preserves` can't stand in for it, because it
runs one operation at a time; `examples/account-actor` has a design that
passes the one and fails the other. Serialisability stays with the search.
Examples: `examples/booking-race`, and
`examples/event-feed`, whose shortest trace tribrach-data replays on
PostgreSQL step by step (its `REPRO.md` tells it as a bug story), and two
more repros in the same shape: `examples/payment-retry` (an idempotency
key checked, then inserted, charges twice) and `examples/ledger-ids` (a
rejected posting burns a sequence number).

**Spec packs.** `Tribrach.Pack` lets a project inherit shared rules from a
spec pack (`specpack-*`, such as HTTP semantics from the RFCs) instead of
writing its own. A pack writes its rules against a small vocabulary model;
the project supplies a `View` of its states and operations, and
`Rule.comap` rewrites each pack rule in the project's terms, so cards,
conflicts and the spec check treat it like a hand-written rule. Pack rules
are functions of named parameters with the pack's defaults and bounds, and
each has a stable id and a stamp of what it means (id, sentence, parameter
values). Setting a rule away from its default needs a declared override,
stamped against the default and the rule as set, with a ticket. `Pack.check`
reports an undeclared override (`TR1101`), a default that moved since the
override (`TR1102`), a setting that changed since it (`TR1103`), a missing
or schemeless ticket (`TR1104`), an override for a rule not inherited
(`TR1105`), a value outside the pack's bounds (`TR1106`) and a rule
inherited twice (`TR1107`). Inherited rules carry the requirements they
meet (`Spec.req`), so spec drift and the ticket gate cover them. Upgrade
reports, a pack index format and pack descriptors come next (issue #133).
Example: `examples/specpack-http` (a minimal example pack and a client that uses it; the published `specpack-http` lives in its own repository).

**Rules that can't both hold.** `Tribrach.Conflicts` checks a rule set
before a model follows it: wherever two rules apply to the same state and
operation, some outcome (the setup's `outcomes` and every reachable state)
must satisfy both. A pair that no outcome satisfies is a conflict, reported
with the shortest way to reach it. It reads only the rules, operations and
reachable states, so it works while the rules are still being agreed.
Example: `examples/rule-conflicts`.

`Setup.main` gives a ready-made command (`--write`, `--check`, `--json`),
and `Setup.json` emits `tribrach.cards.v1`. The cards are checked over the
search, not proved. Examples: `examples/feedback-triage` and the smaller
`examples/rule-cards`.

## Build plan

Tribrach is written fresh against this design and its own neutral examples.
It does not copy code from any application, and nothing here depends on one.
Applications adopt released versions and migrate their own annotations to the
`//tribrach:` syntax as their own work.

1. Core formats and exporters: manifest, vectors and stamps (done), claims.
2. `tribrach-go`: `go vet` analyzer and vector replay.
3. `tribrach-swift`: SwiftSyntax analyzer, SwiftPM plugins and vector replay.
4. `tribrach-data`: data contracts and adapters, demonstrated on a neutral
   example (a to-do app with three schema versions).
