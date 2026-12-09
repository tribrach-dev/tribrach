# Rule cards

Generated from the model. Don't edit by hand: CI fails if this page is out of date.

Every example below was found by search. The search tries all 12 states
that can be reached in up to 4 actions, and every action on each one.
"Checked" means true in all of those cases, not proved for every possible state.

## 1. http.status.success-final

A 2xx response completes the request; it is not retried. (From specpack-http 0.1, rule http.status.success-final.)

States FR-001 in the spec.

Checked on 4 situations; the model follows the rule in every one.

It can say no: waiting after 0 retries then `200` must not give waiting after 0 retries.
It catches 1 of the 3 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| waiting after 0 retries | `200` | done after 0 retries |
| retrying after 2 retries | `200` | done after 2 retries |
| retrying after 3 retries | `200` | done after 3 retries |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| keeps retrying a 200 | waiting after 0 retries | `200` | retrying after 1 retries |

## 2. http.retry.client-errors

A 4xx response fails the request, except [408, 429], which are retried up to 3 times. (From specpack-http 0.1, rule http.retry.client-errors; retryable [408, 429], maxRetries 3.)

States FR-002 in the spec.

Checked on 12 situations; the model follows the rule in every one.

It can say no: waiting after 0 retries then `404` must not give waiting after 0 retries.
It catches 1 of the 3 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| waiting after 0 retries | `404` | failed after 0 retries |
| retrying after 2 retries | `404` | failed after 2 retries |
| retrying after 3 retries | `429` | failed after 3 retries |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| retries a 404 | waiting after 0 retries | `404` | retrying after 1 retries |

## 3. http.retry.server-errors

A 5xx response is retried up to 3 times, except [501, 505, 525, 526], which fail the request at once. (From specpack-http 0.1, rule http.retry.server-errors; final [501, 505, 525, 526], maxRetries 3.)

States FR-003 in the spec.

Checked on 28 situations; the model follows the rule in every one.

It can say no: waiting after 0 retries then `500` must not give waiting after 0 retries.
It catches 1 of the 3 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| waiting after 0 retries | `500` | retrying after 1 retries |
| retrying after 2 retries | `500` | retrying after 3 retries |
| retrying after 3 retries | `527` | failed after 3 retries |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| retries a bad origin certificate | waiting after 0 retries | `525` | retrying after 1 retries |

## Bugs these rules would miss

The search tried 3 realistic bugs against every rule.

Every one is caught by at least one rule.

## Findings

Scope: 132 situations (every state reachable in up to 4 actions, times
every action) and 20 possible outcomes. Model violations, rules that
never apply and rules that never say no fail the build. Coverage findings don't: they
describe the list of known bugs, not the rule.

None: every rule applies, can say no, and catches at least one known bug.
