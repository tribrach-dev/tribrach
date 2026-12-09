# Rules that can't both hold

Two teams each write a reasonable rule for parking refunds:

- **Refund window** (support): a refund asked for within 30 minutes of
  paying is granted.
- **No refunds after settlement** (finance): once a payment is settled, it
  is never refunded.

A settlement batch can run inside the refund window, and then a refund
request falls under both rules. No outcome satisfies both, so no code can
be right. `Tribrach.Conflicts` finds this from the rules alone, before any
code exists: for every reachable state and operation where two rules apply,
it asks whether some possible outcome satisfies both, and reports the pair
that can't with the shortest way to get there.

[CONFLICTS.md](CONFLICTS.md) is the report for the rules as written: one
conflict, reached by `pay` then `settle`, then `refund`.
[FIXED.md](FIXED.md) is the report once finance's rule says how a settled
payment is refunded ("never reversed; a refund of it is issued as a
credit"): no conflict.

```sh
lake build
lake exe conflicts written --expect-conflict   # the conflict (CONFLICTS.md)
lake exe conflicts fixed                        # no conflict (FIXED.md)
```

`check.sh` keeps both pages current, fails if the written rules stop
conflicting (they are kept as a negative example), and checks that without
`--expect-conflict` they fail the build. `Refunds.lean` also pins down which
pair clashes.

The check reads the rules, the operations and the states they reach. It
doesn't use what the model's own step does in the conflicting case, so it
works while the rules are still being agreed. Once they are, the rule cards
(`examples/rule-cards`) check that a model follows them.

## The agreed decision

Once the fixed rules are agreed, `Policy.lean` writes the decision they ask
for as a model step, `Refunds.agreedStep`: a refund inside the window
reverses an unsettled payment and credits a settled one; anything else
changes nothing. It is checked three ways:

- the rule cards find no model violation, and every seeded wrong decision
  (reversing a settled payment, ignoring the window, refusing every refund)
  breaks an agreed rule;
- `agreed_follows_rules_everywhere` proves every agreed rule holds on all
  32 states and 4 operations, reachable or not;
- `agreed_preserves` proves a payment is still returned at most once.

Host code links to `Refunds.agreedStep` and replays
[exported/refunds.vectors.json](exported/refunds.vectors.json): four short
stories plus one case for each of the 128 state and operation pairs, so a
host step that passes them all agrees with the decision everywhere.
`lake exe conflicts vectors` prints them; `check.sh` keeps the file current.

## Spec changes need a ticket

[SPEC.md](SPEC.md) is the spec the rules were written from, and each rule
records its requirement's stamp. Fixing finance's rule is a spec change, so
the rule records the work item that asked for it and the text it replaced:

```lean
requirements := [Spec.req "FR-002" "fe33d8cad49e0bb6" (was := "11e7d7e4212f1b30") (ticket := "gh:#7")]
```

The ticket gate (`cards --spec … --base SPEC.md`) checks every change
against the base spec, with no tracker call and no model:

```sh
lake exe conflicts written --json --expect-conflict > conflicts.json
lake exe conflicts spec fixed SPEC.fixed.md --base SPEC.md --require-ticket       # passes
lake exe conflicts spec unticketed SPEC.fixed.md --base SPEC.md --require-ticket  # TR0724: no ticket asked for the edit
lake exe conflicts spec window SPEC.window.md --base SPEC.md --conflicts conflicts.json --require-ticket
  # TR0727: jira:PAY-8 widened FR-001, whose rule still conflicts with FR-002's
```

`check.sh` runs all three.

