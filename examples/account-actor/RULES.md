# Rule cards

Generated from the model. Don't edit by hand: CI fails if this page is out of date.

Every example below was found by search. The search tries all 7 states
that can be reached in up to 2 actions, and every action on each one.
"Checked" means true in all of those cases, not proved for every possible state.

## 1. Withdrawing

A withdrawal the balance covers takes exactly that amount.

Checked on 7 situations; the model follows the rule in every one.

It can say no: balance 100 then `withdraw 100` must not give balance -100.
It catches 1 of the 3 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| balance 100 | `withdraw 100` | balance 0 |
| balance 150 | `withdraw 60` | balance 90 |
| balance 200 | `withdraw 60` | balance 140 |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| a withdrawal does nothing | balance 100 | `withdraw 100` | balance 100 |

## 2. Withdrawing too much

A withdrawal the balance doesn't cover changes nothing.

Checked on 7 situations; the model follows the rule in every one.

It can say no: balance 0 then `withdraw 100` must not give balance -100.
It catches 1 of the 3 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| balance 0 | `withdraw 100` | balance 0 |
| balance 40 | `withdraw 60` | balance 40 |
| balance 90 | `withdraw 100` | balance 90 |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| withdraws without checking | balance 0 | `withdraw 100` | balance -100 |

## 3. Depositing

A deposit adds exactly that amount.

Checked on 7 situations; the model follows the rule in every one.

It can say no: balance 100 then `deposit 50` must not give balance -100.
It catches 1 of the 3 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| balance 100 | `deposit 50` | balance 150 |
| balance 150 | `deposit 50` | balance 200 |
| balance 200 | `deposit 50` | balance 250 |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| a deposit is lost | balance 100 | `deposit 50` | balance 100 |

## Bugs these rules would miss

The search tried 3 realistic bugs against every rule.

Every one is caught by at least one rule.

## Findings

Scope: 21 situations (every state reachable in up to 2 actions, times
every action) and 11 possible outcomes. Model violations, rules that
never apply and rules that never say no fail the build. Coverage findings don't: they
describe the list of known bugs, not the rule.

None: every rule applies, can say no, and catches at least one known bug.

## Running at the same time

Every reachable state, with two operations started together and every
interleaving of their steps. Each distinct situation is visited once, so each trace is
a shortest one, and a "no" is complete within that bound.

### Check, then approve

Searched 7 start states and 6 choices of operations; 514 situations visited.

- **`withdraw 100`, `withdraw 100` together breaks "the balance is never negative".** From balance 100:

  1. `withdraw 100` (1): checks the balance covers 100, then awaits approval if it does
  2. `withdraw 100` (2): checks the balance covers 100, then awaits approval if it does
  3. `withdraw 100` (1): withdraws 100
  4. `withdraw 100` (2): withdraws 100

  Ends in balance -100.

- **`withdraw 100`, `withdraw 60` together breaks "the balance is never negative".** From balance 100:

  1. `withdraw 100` (1): checks the balance covers 100, then awaits approval if it does
  2. `withdraw 60` (2): checks the balance covers 60, then awaits approval if it does
  3. `withdraw 100` (1): withdraws 100
  4. `withdraw 60` (2): withdraws 60

  Ends in balance -60.

- **`withdraw 60`, `withdraw 60` together breaks "the balance is never negative".** From balance 100:

  1. `withdraw 60` (1): checks the balance covers 60, then awaits approval if it does
  2. `withdraw 60` (2): checks the balance covers 60, then awaits approval if it does
  3. `withdraw 60` (1): withdraws 60
  4. `withdraw 60` (2): withdraws 60

  Ends in balance -20.

### Approve, then check

Searched 7 start states and 6 choices of operations; 591 situations visited.

**No race.** No interleaving breaks an invariant, and every one ends where some one-at-a-time order would.

### Check twice

Searched 7 start states and 6 choices of operations; 552 situations visited.

**No race.** No interleaving breaks an invariant, and every one ends where some one-at-a-time order would.
