# Feature: retrying client

## Requirements

- **FR-001**: A successful response completes the request.
- **FR-002**: A client error fails the request, except "request timeout" and "too many requests", which are retried up to 3 times.
- **FR-003**: A server error is retried up to 3 times, except "not implemented", "version not supported", a failed TLS handshake with the origin and an invalid origin certificate, which fail at once.
