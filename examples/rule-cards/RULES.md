# Rule cards

Generated from the model. Don't edit by hand: CI fails if this page is out of date.

Every example below was found by search. The search tries all 3 states
that can be reached in up to 3 actions, and every action on each one.
"Checked" means true in all of those cases, not proved for every possible state.

## 1. Booking

Booking takes one more seat while one is free.

Checked on 2 situations; the model follows the rule in every one.

It can say no: 0 of 2 taken then `book` must not give 0 of 2 taken.
It catches 1 of the 3 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| 0 of 2 taken | `book` | 1 of 2 taken |
| 1 of 2 taken | `book` | 2 of 2 taken |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| booking takes two seats | 0 of 2 taken | `book` | 2 of 2 taken |

## 2. Booking when full

Booking when both seats are taken changes nothing.

Checked on 1 situations; the model follows the rule in every one.

It can say no: 2 of 2 taken then `book` must not give 0 of 2 taken.
It catches 1 of the 3 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| 2 of 2 taken | `book` | 2 of 2 taken |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| booking when full overbooks | 2 of 2 taken | `book` | 3 of 2 taken |

## 3. Cancelling

Cancelling frees one seat, if any is taken.

Checked on 3 situations; the model follows the rule in every one.

It can say no: 0 of 2 taken then `cancel` must not give 1 of 2 taken.
It catches 1 of the 3 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| 0 of 2 taken | `cancel` | 0 of 2 taken |
| 1 of 2 taken | `cancel` | 0 of 2 taken |
| 2 of 2 taken | `cancel` | 1 of 2 taken |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| cancelling frees every seat | 2 of 2 taken | `cancel` | 0 of 2 taken |

## Bugs these rules would miss

The search tried 3 realistic bugs against every rule.

Every one is caught by at least one rule.

## Findings

Scope: 6 situations (every state reachable in up to 3 actions, times
every action) and 4 possible outcomes. Model violations, rules that
never apply and rules that never say no fail the build. Coverage findings don't: they
describe the list of known bugs, not the rule.

None: every rule applies, can say no, and catches at least one known bug.

## Did you know?

Questions about the rules, answered with the shortest example a tabled search
finds. The search never visits the same situation twice, so a "no" can cover
sequences of any length.

### Can more than two seats be taken?

**No**, never, in any number of actions: the search visited all 3 situations reachable from no seats taken.
