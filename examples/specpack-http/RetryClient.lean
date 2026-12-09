import SpecpackHttp
import SpecpackHttpEdge

/-!
# A retrying client that uses specpack-http

The client sits behind an edge proxy, so it sees the proxy's origin error
codes too. Its own model counts tries and tracks a status; the view maps
that onto the pack's vocabulary, and the client inherits the pack's three
rules instead of writing its own.

It keeps the pack's defaults except one: a failed TLS handshake or an
invalid certificate at the origin (525, 526) won't change on a retry, so
they are final too. That is a declared override, with the ticket that asked
for it. FR-003 says the same in words, and the inherited rule records its
stamp, so editing either one shows.

Negative cases, each kept so CI checks it stays red:

* `undeclared`: the same setting with no override (`TR1101`).
* `widened`: 527 made final in the client and the rule, without re-declaring
  the override (`TR1103`). `widenedTicketed` re-declares it for a new ticket
  and passes: one parameter change, on the record.
* `tooMany`: 50 retries, more than the pack allows (`TR1106`).
-/

open Tribrach Cards Pack

namespace RetryClient

inductive Status where
  | waiting | again | ok | gaveUp
  deriving DecidableEq, Repr

structure State where
  tries : Nat := 0
  status : Status := .waiting
  deriving DecidableEq, Repr

inductive Op where
  | got (code : Nat)
  deriving DecidableEq, Repr

def maxRetries : Nat := 3

/-- What the client does with a response, given the 5xx codes it treats as final. -/
def stepWith (final : List Nat) : Op → State → State
  | .got c, s =>
    if s.status == .ok || s.status == .gaveUp then s
    else if 200 ≤ c && c ≤ 299 then { s with status := .ok }
    else if (c == 408 || c == 429 || (500 ≤ c && c ≤ 599 && !final.contains c)) then
      if s.tries < maxRetries then { tries := s.tries + 1, status := .again } else { s with status := .gaveUp }
    else if 400 ≤ c && c ≤ 599 then { s with status := .gaveUp }
    else s

def clientFinal : List Nat := [501, 505] ++ SpecpackHttp.Edge.final

abbrev model : Model where
  State := State
  Inv := fun s => s.tries ≤ maxRetries
  Op := Op
  step := stepWith clientFinal

/-- The client's model in the pack's vocabulary. -/
def view : View model SpecpackHttp.vocab where
  state s := { attempts := s.tries, outcome := match s.status with
    | .waiting => .pending | .again => .retrying | .ok => .done | .gaveUp => .failed }
  op | .got c => some (.respond c)

open SpecpackHttp in
def inherited (final : List Nat) (retries : Nat := maxRetries) : List (Inherited model) :=
  [successFinal.inherit successFinal view [Spec.req "FR-001" "b23fc3348fca27e3"],
   (clientErrors (maxRetries := retries)).inherit (default "http.retry.client-errors") view
     [Spec.req "FR-002" "509a5070b979ec1a"],
   (serverErrors (final := final) (maxRetries := retries)).inherit (default "http.retry.server-errors") view
     [Spec.req "FR-003" "ae07293d9b441100"]]

def uses : List (Inherited model) := inherited clientFinal

/-- 525 and 526 made final, for the ticket that asked. -/
def overrides : List Override :=
  [override "http.retry.server-errors" "42eca9f56d73308e" "7265671038b220be"
    "a failed TLS handshake or an invalid origin certificate won't change on a retry" (ticket := "gh:#12")]

def showState (s : State) : String :=
  let st := match s.status with
    | .waiting => "waiting" | .again => "retrying" | .ok => "done" | .gaveUp => "failed"
  s!"{st} after {s.tries} retries"

def responses : List Op := [200, 404, 408, 429, 500, 501, 503, 520, 525, 526, 527].map .got

def outcomes : List State :=
  (List.range (maxRetries + 2)).flatMap fun n => [.waiting, .again, .ok, .gaveUp].map fun st => { tries := n, status := st }

def setup (m : Model) (rules : List (Rule m)) (start : m.State) (outs : List m.State) (same : m.State → m.State → Bool)
    (showS : m.State → String) (ops : List m.Op) (showO : m.Op → String) : Setup m :=
  { ops, start, depth := 4, same, showState := showS, showOp := showO, outcomes := outs, rules }

/-- The client as it ships: the pack's rules, one declared override. -/
def client : Setup model :=
  { setup model (Pack.rules uses) {} outcomes (· == ·) showState responses (fun | .got c => s!"`{c}`") with
    bugs := [
      { name := "retries a bad origin certificate", step := stepWith [501, 505] },
      { name := "retries a 404", step := fun
          | .got 404, s => if s.status == .waiting || s.status == .again then { tries := s.tries + 1, status := .again } else s
          | o, s => stepWith clientFinal o s },
      { name := "keeps retrying a 200", step := fun
          | .got 200, s => if s.status == .waiting || s.status == .again then { tries := s.tries + 1, status := .again } else s
          | o, s => stepWith clientFinal o s }] }

/-- The client treating 527 as final too. -/
abbrev widenedModel : Model := { model with step := stepWith (clientFinal ++ [527]) }

def viewW : View widenedModel SpecpackHttp.vocab := { state := view.state, op := view.op }

open SpecpackHttp in
def widenedUses : List (Inherited widenedModel) :=
  [successFinal.inherit successFinal viewW [Spec.req "FR-001" "b23fc3348fca27e3"],
   clientErrors.inherit (default "http.retry.client-errors") viewW [Spec.req "FR-002" "509a5070b979ec1a"],
   (serverErrors (final := clientFinal ++ [527])).inherit (default "http.retry.server-errors") viewW
     [Spec.req "FR-003" "ae07293d9b441100"]]

def widened : Setup widenedModel :=
  setup widenedModel (Pack.rules widenedUses) ({} : State) outcomes (· == ·) showState responses (fun | .got c => s!"`{c}`")

/-- 527 made final, the override re-declared for the ticket that asked. -/
def widenedOverrides : List Override :=
  [override "http.retry.server-errors" "42eca9f56d73308e" "cab28494351664fc"
    "527 (tunnel failure) won't change on a retry either" (ticket := "gh:#13")]

/-- 50 retries: more than the pack allows. -/
def tooMany : List (Inherited model) := inherited clientFinal (retries := 50)

/-! ## Pinned results -/

private def codes (uses : List (Inherited m)) (os : List Override) : List (String × String) :=
  (Pack.check uses os).map fun f => (f.code, f.id)

-- the client follows every inherited rule, and its one override is on the record
#guard client.problems.isEmpty
#guard codes uses overrides == []
-- the same setting, undeclared
#guard codes uses [] == [("TR1101", "http.retry.server-errors")]
-- an override with no ticket
#guard codes uses [{ (overrides.headD default) with ticket := "" }] == [("TR1104", "http.retry.server-errors")]
-- 527 made final without re-declaring; then re-declared for its ticket
#guard widened.problems.isEmpty
#guard codes widenedUses overrides == [("TR1103", "http.retry.server-errors")]
#guard codes widenedUses widenedOverrides == []
-- widening only the rule, not the client: the cards find the client still retries 527
#guard !(setup model (Pack.rules (inherited (clientFinal ++ [527]))) {} outcomes (· == ·) showState responses (fun | .got c => s!"`{c}`")).problems.isEmpty
-- more retries than the pack allows
#guard (codes tooMany overrides).contains ("TR1106", "http.retry.server-errors")
-- an override for a rule the client doesn't inherit
#guard codes uses (overrides ++ [override "http.cache.max-age" "0000000000000000" "0000000000000000" "x" (ticket := "gh:#1")]) == [("TR1105", "http.cache.max-age")]

end RetryClient
