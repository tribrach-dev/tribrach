# Example: a spec pack and a client that uses it

This is an example of a spec pack, kept small to test core's pack mechanism.
It is not the published pack, and nothing should depend on it. The real
`specpack-http` starts in its own repository.

A **spec pack** holds shared, checkable rules for one domain, written once
so projects inherit them instead of writing their own (`Tribrach.Pack`,
issue #133). This folder holds a minimal HTTP pack and a project that
uses it.

**The pack** (`SpecpackHttp.lean`) has a small vocabulary every retrying
HTTP client shares (attempts, where the request stands, each response's
status code) and three rules from RFC 9110, each a function of its
parameters with the pack's defaults and bounds:

| Rule | Source | Parameters (default) |
| --- | --- | --- |
| `http.status.success-final` | RFC 9110 §15.3 | none |
| `http.retry.client-errors` | RFC 9110 §15.5, RFC 6585 §4 | `retryable` ([408, 429], 4xx only), `maxRetries` (3, at most 10) |
| `http.retry.server-errors` | RFC 9110 §15.6 | `final` ([501, 505], 5xx only), `maxRetries` (3, at most 10) |

**The client** (`RetryClient.lean`) has its own model: tries and a status.
A `View` maps it onto the pack's vocabulary, and it inherits all three
rules. It keeps the defaults except one: "network authentication required"
(511, RFC 6585 §6) won't change on a retry until someone signs in, so the
client makes it final. That is a declared override, stamped against
the pack's default and the rule as set, with the ticket that asked for it:

```lean
override "http.retry.server-errors" "42eca9f56d73308e" "0ed44095ae023b78"
  "a retry won't sign in to the network" (ticket := "gh:#12")
```

Each inherited rule records the requirement it meets in
[SPEC.md](SPEC.md), so the spec check ([SPEC-CHECK.md](SPEC-CHECK.md)) and
the ticket gate cover it. [CARDS.md](CARDS.md) shows the cards: every
rule is the pack's, labelled with its pack, id and settings, and checked
against the client's model with seeded bugs.

```sh
lake exe retry pack client             # inherited rules and overrides: passes
lake exe retry pack undeclared         # TR1101: set away from the default, no override
lake exe retry pack widened            # TR1103: 508 made final, override not re-declared
lake exe retry pack widened-ticketed   # passes: re-declared for gh:#13
lake exe retry pack too-many           # TR1106: 50 retries, more than the pack allows
```

Making "loop detected" (508, RFC 5842 §7.2) final too is one parameter change. Without a new override it
fails (`TR1103`); with one, naming the ticket, it passes. `RetryClient.lean`
also pins that widening only the rule, and not the client, makes the cards
find the client still retrying 508. `check.sh` runs all of it.
