import Tribrach.Stratified

/-!
# Does personal data reach telemetry?

A made-up note-taking app, described as facts about where data goes. The
rules say what "ends up in" and "reaches telemetry" mean, unless the data is
redacted on the way. Queries answer questions an
architect or product manager might ask, each with a plain-English why tree.
-/

namespace DataFlow

open Tribrach.Logic

def c (s : String) : Term := .const s
def v (s : String) : Term := .var s
def fact (p : String) (args : List String) : Fact := { pred := p, args }
def atom (p : String) (args : List Term) : Atom := { pred := p, args }

/-- What the app does with data. In a real project the language instruments
would extract these facts from code. -/
def facts : List Fact := [
  fact "personal" ["email"],
  fact "personal" ["location"],
  fact "flows" ["email", "account"],
  fact "flows" ["account", "crash_report"],
  fact "flows" ["location", "note_metadata"],
  fact "flows" ["note_metadata", "sync_payload"],
  fact "flows" ["note_metadata", "usage_event"],
  fact "flows" ["note_text", "sync_payload"],
  fact "telemetry" ["crash_report"],
  fact "telemetry" ["usage_event"],
  fact "redacted" ["email", "crash_report"]
]

def rules : List Rule := [
  { name := "sent directly"
    head := atom "reaches" [v "X", v "Y"]
    body := [atom "flows" [v "X", v "Y"]] },
  { name := "sent along a chain"
    head := atom "reaches" [v "X", v "Z"]
    body := [atom "flows" [v "X", v "Y"], atom "reaches" [v "Y", v "Z"]] },
  { name := "personal data in telemetry"
    head := atom "exposed" [v "D", v "E"]
    body := [atom "personal" [v "D"], atom "reaches" [v "D", v "E"], atom "telemetry" [v "E"]]
    neg := [atom "redacted" [v "D", v "E"]] },
  { name := "event carries personal data"
    head := atom "leaky" [v "E"]
    body := [atom "exposed" [v "D", v "E"]] },
  -- "unless leaky" negates a derived predicate, so `run` puts this rule in a
  -- stratum above the rules that derive `leaky`.
  { name := "clean event"
    head := atom "clean" [v "E"]
    body := [atom "telemetry" [v "E"], atom "reaches" [v "D", v "E"]]
    neg := [atom "leaky" [v "E"]] }
]

def templates : Templates := [
  ("personal", "$1 is personal data"),
  ("flows", "$1 is sent to $2"),
  ("reaches", "$1 ends up in $2"),
  ("telemetry", "$1 is a telemetry event"),
  ("redacted", "$1 is removed before $2 is sent"),
  ("exposed", "personal data $1 reaches telemetry event $2"),
  ("leaky", "$1 carries personal data"),
  ("clean", "$1 receives data but carries no personal data")
]

/-- A question, the pattern that answers it, and the answers we expect, so CI
notices if the program changes what it says. -/
structure Question where
  ask : String
  pattern : Atom
  expected : List (List String)

def questions : List Question := [
  { ask := "Which personal data reaches a telemetry event?"
    pattern := atom "exposed" [v "D", v "E"]
    expected := [["location", "usage_event"]] },
  { ask := "Where does a user's location end up?"
    pattern := atom "reaches" [c "location", v "Where"]
    expected := [["location", "note_metadata"], ["location", "sync_payload"], ["location", "usage_event"]] },
  { ask := "Does email reach a telemetry event at all, redacted or not?"
    pattern := atom "reaches" [c "email", c "crash_report"]
    expected := [["email", "crash_report"]] },
  { ask := "Does note text reach any telemetry event?"
    pattern := atom "exposed" [c "note_text", v "E"]
    expected := [] },
  { ask := "Which telemetry events receive data but carry no personal data?"
    pattern := atom "clean" [v "E"]
    expected := [["crash_report"]] }
]

/-! ## Why strata matter

Run in one stage, "unless leaky" is read before `leaky` is derived, so both
events look clean. `saturate` says so with `TR0302`; `run` stratifies. -/

#guard (saturate facts rules).issues.map (·.code) == ["TR0302"]
#guard (query (saturate facts rules) (atom "clean" [v "E"])).length == 2
#guard match run facts rules with
  | .ok r => r.strata.length == 2 && r.check && r.complete &&
      (r.query (atom "clean" [v "E"])).map (·.2.fact.args) == [["crash_report"]]
  | .error _ => false

/-- Every leaf of a full why tree is a given fact: trees from the top
stratum reach through the lower ones. -/
def leaves : Why → List Fact
  | .given f => [f]
  | .byRule _ _ _ ps => ps.attach.flatMap (fun ⟨p, _⟩ => leaves p)

#guard match run facts rules with
  | .ok r => (r.query (atom "clean" [v "E"])).all fun (_, w) =>
      match r.why? w.fact with
      | some full => (leaves full).all facts.contains && !(leaves w).all facts.contains
      | none => false
  | .error _ => false

/-- A rule that negates what it derives has no strata. -/
def cyclic : List Rule := rules ++ [
  { name := "quiet chain"
    head := atom "leaky" [v "E"]
    body := [atom "telemetry" [v "E"]]
    neg := [atom "clean" [v "E"]] }]

#guard match run facts cyclic with
  | .error is => is.map (·.code) == ["TR0303", "TR0303"]
  | .ok _ => false

end DataFlow
