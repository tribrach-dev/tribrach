import SpecpackHttp

/-!
# specpack-http, opt-in: edge-proxy origin errors

Some edge proxies answer with codes 520 to 527 when they can't reach or
trust the origin server. They aren't in the RFCs, so they live outside the
base pack. Under the base rule they are 5xx and retried; this module names
the two that won't change on a retry, for projects that want them final.
-/

namespace SpecpackHttp.Edge

/-- The codes, with what each means, in neutral words. -/
def codes : List (Nat × String) :=
  [(520, "the origin returned an unknown error"), (521, "the origin refused the connection"),
   (522, "the connection to the origin timed out"), (523, "the origin is unreachable"),
   (524, "the origin took too long to answer"), (525, "the TLS handshake with the origin failed"),
   (526, "the origin's certificate is invalid"), (527, "a tunnel to the origin failed")]

/-- Codes a retry won't fix: the handshake and the certificate. -/
def final : List Nat := [525, 526]

end SpecpackHttp.Edge
