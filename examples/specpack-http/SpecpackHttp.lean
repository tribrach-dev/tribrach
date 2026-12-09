import Tribrach.Pack

/-!
# specpack-http (draft): status and retry rules from RFC 9110

The vocabulary is what every HTTP client that retries has, whatever its
code looks like: how many attempts it has made, where the request stands,
and the status code of each response. A project maps its own model onto it
with a `Pack.View`.

The rules are in our own words, each with the section it comes from. Each
is a function of its parameters; `defaults` are what the pack recommends.
-/

open Tribrach Cards Pack

namespace SpecpackHttp

def pack : String := "specpack-http 0.1"

/-- Where a request stands. -/
inductive Outcome where
  | pending | retrying | done | failed
  deriving DecidableEq, Repr

structure State where
  attempts : Nat := 0
  outcome : Outcome := .pending
  deriving DecidableEq, Repr

/-- A response arrived with this status code. -/
inductive Op where
  | respond (code : Nat)
  deriving DecidableEq, Repr

/-- The vocabulary. Its step is never run: pack rules are checked on the
project's model through the view. -/
abbrev vocab : Model where
  State := State
  Inv := fun _ => True
  Op := Op
  step := fun _ s => s

def open_ (s : State) : Bool := s.outcome == .pending || s.outcome == .retrying

def codes (xs : List Nat) : String := "[" ++ ", ".intercalate (xs.map toString) ++ "]"

/-- After a response, the request is retried once more if attempts are
left, else it fails. -/
def retried (max : Nat) (b a : State) : Bool :=
  if b.attempts < max then a.outcome == .retrying && a.attempts == b.attempts + 1
  else a.outcome == .failed

/-- RFC 9110 §15.3: a 2xx response means the request succeeded. -/
def successFinal : PackRule vocab :=
  { id := "http.status.success-final", pack, source := "RFC 9110 §15.3"
    rule := { name := "http.status.success-final",
              plain := "A 2xx response completes the request; it is not retried.",
              applies := fun b (.respond c) => open_ b && 200 ≤ c && c ≤ 299
              holds := fun _ _ a => a.outcome == .done } }

/-- RFC 9110 §15.5: a 4xx response is the client's error and repeating the
same request won't help, except for the codes that say "try later" (408
Request Timeout, RFC 9110 §15.5.9; 429 Too Many Requests, RFC 6585 §4). -/
def clientErrors (retryable : List Nat := [408, 429]) (maxRetries : Nat := 3) : PackRule vocab :=
  { id := "http.retry.client-errors", pack, source := "RFC 9110 §15.5, RFC 6585 §4"
    params := [{ name := "retryable", value := codes retryable,
                 allowed := retryable.all (fun c => 400 ≤ c && c ≤ 499), bound := "4xx codes only" },
               { name := "maxRetries", value := toString maxRetries,
                 allowed := maxRetries ≤ 10, bound := "at most 10" }]
    rule := { name := "http.retry.client-errors",
              plain := s!"A 4xx response fails the request, except {codes retryable}, which are retried up to {maxRetries} times.",
              applies := fun b (.respond c) => open_ b && 400 ≤ c && c ≤ 499
              holds := fun b (.respond c) a =>
                if retryable.contains c then retried maxRetries b a else a.outcome == .failed } }

/-- RFC 9110 §15.6: a 5xx response is the server's error and may be
temporary, so it is retried, except for codes that won't change on a retry
(501 Not Implemented, 505 HTTP Version Not Supported by default). -/
def serverErrors (final : List Nat := [501, 505]) (maxRetries : Nat := 3) : PackRule vocab :=
  { id := "http.retry.server-errors", pack, source := "RFC 9110 §15.6"
    params := [{ name := "final", value := codes final,
                 allowed := final.all (fun c => 500 ≤ c && c ≤ 599), bound := "5xx codes only" },
               { name := "maxRetries", value := toString maxRetries,
                 allowed := maxRetries ≤ 10, bound := "at most 10" }]
    rule := { name := "http.retry.server-errors",
              plain := s!"A 5xx response is retried up to {maxRetries} times, except {codes final}, which fail the request at once.",
              applies := fun b (.respond c) => open_ b && 500 ≤ c && c ≤ 599
              holds := fun b (.respond c) a =>
                if final.contains c then a.outcome == .failed else retried maxRetries b a } }

/-- The pack's defaults, by id, for `PackRule.inherit`. -/
def defaults : List (PackRule vocab) := [successFinal, clientErrors, serverErrors]

def default (id : String) : PackRule vocab := (defaults.find? (·.id == id)).getD successFinal

end SpecpackHttp
