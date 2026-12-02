# Rule cards

Generated from the model. Don't edit by hand: CI fails if this page is out of date.

Every example below was found by search. The search tries all 3 states
that can be reached in up to 3 actions, and every action on each one.
"Checked" means true in all of those cases, not proved for every possible state.

## 1. Booking

Booking takes a seat and sells a ticket while a seat is free.

Checked on 2 situations; the model follows the rule in every one.

It can say no: 0 taken, 0 sold then `book` must not give 0 taken, 0 sold.
It catches 0 of the 2 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| 0 taken, 0 sold | `book` | 1 taken, 1 sold |
| 1 taken, 1 sold | `book` | 2 taken, 2 sold |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |

## 2. Booking when full

Booking when both seats are taken changes nothing.

Checked on 1 situations; the model follows the rule in every one.

It can say no: 2 taken, 2 sold then `book` must not give 0 taken, 0 sold.
It catches 1 of the 2 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| 2 taken, 2 sold | `book` | 2 taken, 2 sold |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| booking when full sells a ticket anyway | 2 taken, 2 sold | `book` | 2 taken, 3 sold |

## 3. Cancelling

Cancelling gives back a seat and a ticket, if any were taken.

Checked on 3 situations; the model follows the rule in every one.

It can say no: 0 taken, 0 sold then `cancel` must not give 0 taken, 1 sold.
It catches 1 of the 2 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| 0 taken, 0 sold | `cancel` | 0 taken, 0 sold |
| 1 taken, 1 sold | `cancel` | 0 taken, 0 sold |
| 2 taken, 2 sold | `cancel` | 1 taken, 1 sold |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| cancelling gives back the seat but not the ticket | 1 taken, 1 sold | `cancel` | 0 taken, 1 sold |

## Bugs these rules would miss

The search tried 2 realistic bugs against every rule.

Every one is caught by at least one rule.

## Findings

Scope: 6 situations (every state reachable in up to 3 actions, times
every action) and 16 possible outcomes. Model violations, rules that
never apply and rules that never say no fail the build. Coverage findings don't: they
describe the list of known bugs, not the rule.

- no known bug caught: "Booking": none of the 2 known bugs breaks it

## Running at the same time

Every reachable state, with two operations started together and every
interleaving of their steps. Each distinct situation is visited once, so each trace is
a shortest one, and a "no" is complete within that bound.

### Read, then write

Searched 3 start states and 3 choices of operations; 120 situations visited.

- **`book`, `cancel` together breaks "every ticket has a seat".** From 1 taken, 1 sold:

  1. `book` (1): reads the seats taken
  2. `cancel` (2): gives back a seat and a ticket
  3. `book` (1): writes 2 taken and sells a ticket

  Ends in 2 taken, 1 sold.

- **`book`, `book` together breaks "every ticket has a seat".** From 0 taken, 0 sold:

  1. `book` (1): reads the seats taken
  2. `book` (2): reads the seats taken
  3. `book` (1): writes 1 taken and sells a ticket
  4. `book` (2): writes 1 taken and sells a ticket

  Ends in 1 taken, 2 sold.

### Conditional write

Searched 3 start states and 3 choices of operations; 179 situations visited.

**No race.** No interleaving breaks an invariant, and every one ends where some one-at-a-time order would.
