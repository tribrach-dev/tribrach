# specpack-http (draft) and a client that uses it

A **spec pack** holds shared, checkable rules for one domain, written once
so projects inherit them instead of writing their own (`Tribrach.Pack`,
issue #133). This folder holds a draft of the HTTP pack and a project that
uses it. The pack moves to its own repository (`specpack-http`) at its
first release.

**The pack** (`SpecpackHttp.lean`) has a small vocabulary every retrying
HTTP client shares (attempts, where the request stands, each response's
status code) and three rules from RFC 9110, each a function of its
parameters with the pack's defaults and bounds:

| Rule | Source | Parameters (default) |
| --- | --- | --- |
| `http.status.success-final` | RFC 9110 §15.3 | none |
| `http.retry.client-errors` | RFC 9110 §15.5, RFC 6585 §4 | `retryable` ([408, 429], 4xx only), `maxRetries` (3, at most 10) |
| `http.retry.server-errors` | RFC 9110 §15.6 | `final` ([501, 505], 5xx only), `maxRetries` (3, at most 10) |

`SpecpackHttpEdge.lean` is an opt-in module for the edge-proxy origin
codes 520 to 527, which the RFCs don't define.

**The client** (`RetryClient.lean`) has its own model: tries and a status.
A `View` maps it onto the pack's vocabulary, and it inherits all three
rules. It keeps the defaults except one: a failed TLS handshake or an
invalid certificate at the origin (525, 526) won't change on a retry, so
the client makes them final. That is a declared override, stamped against
the pack's default and the rule as set, with the ticket that asked for it:

```lean
override "http.retry.server-errors" "42eca9f56d73308e" "7265671038b220be"
  "a failed TLS handshake or an invalid origin certificate won't change on a retry" (ticket := "gh:#12")
```

Each inherited rule records the requirement it meets in
[SPEC.md](SPEC.md), so the spec check ([SPEC-CHECK.md](SPEC-CHECK.md)) and
the ticket gate cover it. [CARDS.md](CARDS.md) shows the cards: every
rule is the pack's, labelled with its pack, id and settings, and checked
against the client's model with seeded bugs.

```sh
lake exe retry pack client             # inherited rules and overrides: passes
lake exe retry pack undeclared         # TR1101: set away from the default, no override
lake exe retry pack widened            # TR1103: 527 made final, override not re-declared
lake exe retry pack widened-ticketed   # passes: re-declared for gh:#13
lake exe retry pack too-many           # TR1106: 50 retries, more than the pack allows
```

Making 527 final too is one parameter change. Without a new override it
fails (`TR1103`); with one, naming the ticket, it passes. `RetryClient.lean`
also pins that widening only the rule, and not the client, makes the cards
find the client still retrying 527. `check.sh` runs all of it.
