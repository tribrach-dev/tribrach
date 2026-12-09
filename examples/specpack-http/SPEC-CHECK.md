# Spec check

Each requirement in `SPEC.md` with the rules that state it. A rule records the stamp of the
text it was written from, so editing a requirement shows here until its rule is read again.

3 requirements: 3 current, 0 changed since their rule, 0 with no rule, 0 with an open question, 0 declared not a rule.

## FR-001

> A successful response completes the request.

Status: a rule states it, written from this text. Stamp `b23fc3348fca27e3`.

Rule **http.status.success-final**: A 2xx response completes the request; it is not retried. (From specpack-http 0.1, rule http.status.success-final.)

| Before | Action | After |
| --- | --- | --- |
| waiting after 0 retries | `200` | done after 0 retries |
| retrying after 2 retries | `200` | done after 2 retries |
| retrying after 3 retries | `200` | done after 3 retries |

## FR-002

> A client error fails the request, except "request timeout" and "too many requests", which are retried up to 3 times.

Status: a rule states it, written from this text. Stamp `509a5070b979ec1a`.

Rule **http.retry.client-errors**: A 4xx response fails the request, except [408, 429], which are retried up to 3 times. (From specpack-http 0.1, rule http.retry.client-errors; retryable [408, 429], maxRetries 3.)

| Before | Action | After |
| --- | --- | --- |
| waiting after 0 retries | `404` | failed after 0 retries |
| retrying after 2 retries | `404` | failed after 2 retries |
| retrying after 3 retries | `429` | failed after 3 retries |

## FR-003

> A server error is retried up to 3 times, except "not implemented", "version not supported", a failed TLS handshake with the origin and an invalid origin certificate, which fail at once.

Status: a rule states it, written from this text. Stamp `ae07293d9b441100`.

Rule **http.retry.server-errors**: A 5xx response is retried up to 3 times, except [501, 505, 525, 526], which fail the request at once. (From specpack-http 0.1, rule http.retry.server-errors; final [501, 505, 525, 526], maxRetries 3.)

| Before | Action | After |
| --- | --- | --- |
| waiting after 0 retries | `500` | retrying after 1 retries |
| retrying after 2 retries | `500` | retrying after 3 retries |
| retrying after 3 retries | `527` | failed after 3 retries |

## What the spec doesn't say

88 of the 132 situations the search reached fall under no rule. For each, either a
requirement should say what happens, or the model's choice is fine and can stay unstated.

| Before | Action | The model does |
| --- | --- | --- |
| done after 0 retries | `200` | done after 0 retries |
| done after 0 retries | `404` | done after 0 retries |
| done after 0 retries | `408` | done after 0 retries |
| done after 0 retries | `429` | done after 0 retries |
| done after 0 retries | `500` | done after 0 retries |
| done after 0 retries | `501` | done after 0 retries |
| done after 0 retries | `503` | done after 0 retries |
| done after 0 retries | `520` | done after 0 retries |
| done after 0 retries | `525` | done after 0 retries |
| done after 0 retries | `526` | done after 0 retries |

and 78 more (`--json` lists them all).
