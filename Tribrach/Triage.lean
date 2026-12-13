import Lean.Data.Json
import Std.Data.TreeMap.Raw
import Tribrach.Model

/-!
# Feedback triage

A user says "this is wrong" and the app attaches a **report**: the model
version, the starting state, the operations they performed, the state the
app showed, and optionally what the user expected instead. Triage replays the
report against a `Model` and sorts it into one of six verdicts, checked in
this order:

1. **malformed:** the report can't be read (a missing or mistyped field).
2. **version-mismatch:** the report names another model version, so replaying
   it against this one would prove nothing.
3. **model-gap:** the report is well formed but shows something the model
   doesn't represent: an operation it doesn't know, or a state field it
   doesn't have. The model needs to grow before the report can be judged.
4. **code-bug:** the app's state breaks a rule, or differs from the model.
5. **expectation-mismatch:** the app followed the model; the user expected
   something else.
6. **cannot-reproduce:** the app, the model and the expectation all agree, or
   there is no expectation to compare.

A report can say its operations were **overlapping**: in flight together,
so the order they ran in isn't known. Then any order of them, one at a
time, is a fair replay. If none reaches what the app showed, and no way of
running in the model does either (`Tribrach.TriageRaces`), the verdict is

7. **race-not-modelled:** the code reached a state that its model can't,
   even with the calls interleaved. Either the code pauses where the model
   doesn't, so a step needs splitting at that pause, or the model misses
   something the code does. It goes to whoever owns the model, as model-gap
   does.

## Using it in a project

A project supplies a `Subject` for its model: the version string, how to read
and write states and operations as JSON, and an executable rule check that is
proved to agree with the model's invariant (`sound`). Nothing else is
project-specific:

```lean
def subject : Triage.Subject myModel := { version := "orders.v3", … }
def main (args : List String) : IO UInt32 :=
  Triage.main subject args
```

## Report format

`tribrach.report.v1` (`schema/report.schema.json`):

```json
{ "format": "tribrach.report.v1", "id": "r1", "model": "orders.v3",
  "source": { "service": "helpdesk", "ref": "4471" },
  "note": "free text from the user",
  "start": <state>, "ops": [<op>, …], "observed": <state>,
  "expected": <state>, "overlapping": true, "triage": "code-bug" }
```

The reader itself is lenient: only `id`, `ops` and `observed` are required,
and fields it doesn't use (`source`, `app`, `privacy`) are ignored. `format`,
when present, must be `tribrach.report.v1`. `main` with `--json` prints one
`tribrach.triage.v1` result per report (`schema/triage.schema.json`), with the
plain `outcome` (bug, intended, not-covered, need-info) and a `confidence`
counted from named signals (see `signals`). A missing
`start` means the subject's initial state. `triage` is the verdict the report
should get, so a project can keep sample reports as regression tests.

State fields the model doesn't have are found by reading each state and
writing it back: any key that doesn't survive the round trip is named in the
evidence, such as `observed[0].pinned`.
-/

open Lean

namespace Tribrach
namespace Triage

/-- An operation read from a report. -/
inductive Decoded (α : Type) where
  | ok (op : α)
  /-- Well formed, but not an operation the model has. -/
  | unknown (name : String)
  | malformed (why : String)

/-- What a project supplies to triage reports against its model. -/
structure Subject (m : Model) where
  /-- The version reports must name, if they name one. -/
  version : String
  /-- The state a report starts from when it gives none. -/
  initial : m.State
  equal : m.State → m.State → Bool
  /-- The rules a state breaks, by name. Empty means it keeps them all. -/
  broken : m.State → List String
  /-- The executable check agrees with the model's invariant. -/
  sound : ∀ s, broken s = [] → m.Inv s
  decodeState : Json → Except String m.State
  encodeState : m.State → Json
  decodeOp : Json → Decoded m.Op

inductive Verdict where
  | malformed
  | versionMismatch
  | modelGap
  | codeBug
  | expectationMismatch
  | cannotReproduce
  | raceNotModelled
  deriving Repr, BEq, DecidableEq

def Verdict.name : Verdict → String
  | .malformed => "malformed"
  | .versionMismatch => "version-mismatch"
  | .modelGap => "model-gap"
  | .codeBug => "code-bug"
  | .expectationMismatch => "expectation-mismatch"
  | .cannotReproduce => "cannot-reproduce"
  | .raceNotModelled => "race-not-modelled"

/-- The plain answer a reporter or a support lead reads, one of four:

- **bug:** the app broke a rule or left the model (`code-bug`);
- **intended:** the app did what the rules say (`expectation-mismatch`);
- **not-covered:** the rules don't say yet (`model-gap`), or the model can't
  reach what overlapping calls did (`race-not-modelled`);
- **need-info:** the report can't be judged as sent (`malformed`,
  `version-mismatch`, `cannot-reproduce`). -/
inductive Outcome where
  | bug
  | intended
  | notCovered
  | needInfo
  deriving BEq, Repr

def Outcome.name : Outcome → String
  | .bug => "bug"
  | .intended => "intended"
  | .notCovered => "not-covered"
  | .needInfo => "need-info"

def Verdict.outcome : Verdict → Outcome
  | .codeBug => .bug
  | .expectationMismatch => .intended
  | .modelGap | .raceNotModelled => .notCovered
  | .malformed | .versionMismatch | .cannotReproduce => .needInfo

/-- A report once it has been read. -/
structure Report (m : Model) where
  id : String
  version : Option String
  start : m.State
  ops : List (Decoded m.Op)
  observed : m.State
  expected : Option m.State
  note : String
  /-- State fields in the report that the model doesn't have. -/
  fieldGaps : List String
  /-- The operations were in flight together, so their order isn't known. -/
  overlapping : Bool := false

/-- Keys in `sent` that don't survive the round trip to `back`. -/
partial def lostKeys (path : String) (sent back : Json) : List String :=
  match sent, back with
  | .obj kvs, .obj _ =>
    kvs.foldl (fun acc k v =>
      match back.getObjVal? k with
      | .ok v' => acc ++ lostKeys s!"{path}.{k}" v v'
      | .error _ => acc ++ [s!"{path}.{k} isn't in the model"]) []
  | .arr xs, .arr ys =>
    let pairs := xs.toList.zip ys.toList
    ((List.range pairs.length).zip pairs).flatMap (fun p =>
      lostKeys s!"{path}[{p.1}]" p.2.1 p.2.2)
  | _, _ => []

/-- Read one state field, with the keys the model drops. -/
def readState {m : Model} (sub : Subject m) (j : Json) (field : String) :
    Except String (Option (m.State × List String)) :=
  match j.getObjVal? field with
  | .error _ => pure none
  | .ok sj => do
    let s ← (sub.decodeState sj).mapError (fun e => s!"{field}: {e}")
    pure (some (s, lostKeys field sj (sub.encodeState s)))

/-- The envelope format this module reads and the result format it writes. -/
def reportFormat : String := "tribrach.report.v1"
def resultFormat : String := "tribrach.triage.v1"

def Report.read {m : Model} (sub : Subject m) (j : Json) : Except String (Report m) := do
  if let .ok f := j.getObjValAs? String "format" then
    if f != reportFormat then throw s!"unknown report format {f}"
  let id ← j.getObjValAs? String "id"
  let opsJ ← j.getObjValAs? (Array Json) "ops"
  let ops ← ((List.range opsJ.size).zip opsJ.toList).mapM (fun p =>
    match sub.decodeOp p.2 with
    | .malformed e => throw s!"operation {p.1 + 1}: {e}"
    | d => pure d)
  let some (observed, gObs) ← readState sub j "observed"
    | throw "the report has no observed state"
  let start ← readState sub j "start"
  let expected ← readState sub j "expected"
  let version := (j.getObjValAs? String "model").toOption
  let note := (j.getObjValAs? String "note").toOption.getD ""
  let overlapping := (j.getObjValAs? Bool "overlapping").toOption.getD false
  let gStart := (start.map (·.2)).getD []
  let gExp := (expected.map (·.2)).getD []
  return { id, version, ops, observed, note, overlapping,
           start := (start.map (·.1)).getD sub.initial,
           expected := expected.map (·.1),
           fieldGaps := (gStart ++ gObs ++ gExp).eraseDups }

/-- What the report shows that the model doesn't represent. -/
def Report.gaps {m : Model} (r : Report m) : List String :=
  let ops := ((List.range r.ops.length).zip r.ops).filterMap (fun p =>
    match p.2 with
    | .unknown name => some s!"operation \"{name}\" (step {p.1 + 1}) isn't in the model"
    | _ => none)
  ops ++ r.fieldGaps

/-- The operations, when every one of them is in the model. -/
def Report.knownOps {m : Model} (r : Report m) : List m.Op :=
  r.ops.filterMap (fun d => match d with | .ok o => some o | _ => none)

/-- Every order of a list. -/
def orders {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (orders xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun k => p.take k ++ [x] ++ p.drop k

/-- The model's replay of a report: its operations in the report's order,
or, when they overlapped, the first order that reaches what the app showed
(the report's order if none does). -/
def Report.replay {m : Model} (sub : Subject m) (r : Report m) : m.State :=
  let ops := r.knownOps
  let inOrder := m.run ops r.start
  if !r.overlapping then inOrder
  else ((orders ops).map (m.run · r.start)).find? (sub.equal · r.observed) |>.getD inOrder

/-- Overlapping calls that reach a state no order of them reaches, or that
break a rule: the model can't explain it without running them at once. -/
def judgeOverlapping {m : Model} (sub : Subject m) (r : Report m) : Option (Verdict × String) :=
  let ops := r.knownOps
  let reached := (orders ops).any fun o => sub.equal (m.run o r.start) r.observed
  let rules := sub.broken r.observed
  if reached && rules.isEmpty then none
  else
    let what := match rules with
      | [] => [s!"no order of the {ops.length} overlapping calls, one at a time, ends where the app did"]
      | _ => rules.map fun rule => s!"the app's state breaks \"{rule}\", and no order of the {ops.length} overlapping calls, one at a time, does"
    some (.raceNotModelled, "; ".intercalate (what ++
      ["no way of running in the model reaches it either: the code may pause where the model doesn't (split that step at the pause), or the model misses something the code does"]))

/-- Overlapping calls are never called a race the model misses when some
order of them, one at a time, ends where the app did and the app's state
breaks no rule. -/
theorem judgeOverlapping_none {m : Model} (sub : Subject m) (r : Report m)
    {o : List m.Op} (ho : o ∈ orders r.knownOps)
    (he : sub.equal (m.run o r.start) r.observed = true)
    (hb : sub.broken r.observed = []) : judgeOverlapping sub r = none := by
  have hany : (orders r.knownOps).any (fun o => sub.equal (m.run o r.start) r.observed) = true :=
    List.any_eq_true.mpr ⟨o, ho, he⟩
  simp [judgeOverlapping, hany, hb]

/-- Replay a report that has been read and model-checked for gaps. -/
def judge {m : Model} (sub : Subject m) (r : Report m) : Verdict × String :=
  let ops := r.knownOps
  let model := r.replay sub
  match (if r.overlapping then judgeOverlapping sub r else none) with
  | some v => v
  | none =>
  match sub.broken r.observed with
  -- Every broken rule, each quoted, so a reader can match them by name.
  | rules@(_ :: _) => (.codeBug, "; ".intercalate (rules.map fun r => s!"the app's state breaks \"{r}\""))
  | [] =>
    if !sub.equal model r.observed then
      (.codeBug, s!"the app's state differs from the model after {ops.length} operations")
    else
      match r.expected with
      | some e =>
        if !sub.equal e model then
          (.expectationMismatch, if r.overlapping
            then "the calls overlapped, and the app ended where one order of them does; the user expected something else, such as another order"
            else "the app followed the rules; the user expected something else")
        else
          (.cannotReproduce, "the app, the model and the user's expectation all agree")
      | none => (.cannotReproduce, "no expectation given and the app matches the model")

def Report.classify {m : Model} (sub : Subject m) (r : Report m) : Verdict × String :=
  let afterVersion : Verdict × String :=
    match r.gaps with
    | g :: more => (.modelGap, "; ".intercalate (g :: more))
    | [] => judge sub r
  match r.version with
  | some v =>
    if v != sub.version then
      (.versionMismatch, s!"the report was made with {v}; this model is {sub.version}")
    else afterVersion
  | none => afterVersion

/-- A report's operations reproduced by running them at once: the way of
running that races, the problem, the shortest trace and the fix.
`Tribrach.TriageRaces` finds these with the interleaving search. -/
structure AtOnce where
  variant : String
  problem : String
  trace : List String
  fix : Option String := none

/-- A second look for a report: whether its operations, run at once,
reproduce what the user saw. None by default. -/
abbrev Second (m : Model) := Report m → Option AtOnce

/-- What the second look found, for a report a one-at-a-time replay can't
explain (cannot reproduce) or calls a code bug. -/
def atOnceOf {m : Model} (sub : Subject m) (second : Second m) (j : Json) : Option AtOnce :=
  match Report.read sub j with
  | .error _ => none
  | .ok r =>
    match (r.classify sub).1 with
    | .cannotReproduce | .codeBug | .raceNotModelled => second r
    | _ => none

def AtOnce.reason (a : AtOnce) : String :=
  s!"reproduces when run at once ({a.variant}): {a.problem}"

/-- Triage a report as received. With a second look, a report that
reproduces when its operations run at once is a code bug. -/
def classify {m : Model} (sub : Subject m) (j : Json) (second : Second m := fun _ => none) :
    Verdict × String :=
  match Report.read sub j with
  | .error e => (.malformed, s!"the report can't be read: {e}")
  | .ok r =>
    match atOnceOf sub second j with
    | some a => (.codeBug, a.reason)
    | none => r.classify sub

/-- When triage finds no broken rule, the app's state really keeps the
model's invariant, so a later verdict (differs from the model, expectation
mismatch, cannot reproduce) is never hiding a rule violation. -/
theorem kept_rules {m : Model} (sub : Subject m) (r : Report m)
    (h : sub.broken r.observed = []) : m.Inv r.observed :=
  sub.sound _ h

/-- How many places two JSON values differ: object keys and array positions
one level down, or 1 for two different scalars. -/
def diffCount (a b : Json) : Nat :=
  match a, b with
  | .obj x, .obj y =>
    let keys := (x.toArray.map (·.1) ++ y.toArray.map (·.1)).toList.eraseDups
    keys.countP (fun k => (a.getObjValD k).compress != (b.getObjValD k).compress)
  | .arr xs, .arr ys =>
    (List.range (max xs.size ys.size)).countP (fun i =>
      (xs[i]?.map (·.compress)) != (ys[i]?.map (·.compress)))
  | _, _ => if a.compress == b.compress then 0 else 1

/-- One counted signal behind a verdict. Only signals with a count above
zero are listed. -/
structure Signal where
  name : String
  count : Nat

/-- The signals a report gives its verdict, counted from the replay:

- `same-model-version`: the report names the model it was made with;
- `operations-replayed`: operations replayed (every one is in the model);
- `rules-broken`: rules the app's state breaks;
- `places-differ-from-model`: places the app's state differs from the replay;
- `expectation-given`: the user said what they expected;
- `places-expected-differently`: places the expectation differs from the replay;
- `pieces-missing-from-model`: operations or fields the model doesn't have;
- `calls-overlapped`: operations the report says were in flight together;
- `same-trace-reports`: other reports in the batch with the same group;
- `reproduces-at-once`: steps in the shortest interleaving that reproduces
  the report (with a second look). -/
def signals {m : Model} (sub : Subject m) (j : Json) (same : Nat := 0)
    (second : Second m := fun _ => none) : List Signal :=
  let fromReport : List Signal :=
    match Report.read sub j with
    | .error _ => []
    | .ok r =>
      let gaps := r.gaps.length
      let ops := r.knownOps
      let model := r.replay sub
      let enc := sub.encodeState
      [ ⟨"same-model-version", if r.version == some sub.version then 1 else 0⟩,
        ⟨"operations-replayed", if gaps == 0 then ops.length else 0⟩,
        ⟨"rules-broken", if gaps == 0 then (sub.broken r.observed).length else 0⟩,
        ⟨"places-differ-from-model",
          if gaps == 0 then diffCount (enc r.observed) (enc model) else 0⟩,
        ⟨"expectation-given", if r.expected.isSome then 1 else 0⟩,
        ⟨"places-expected-differently",
          match r.expected with
          | some e => if gaps == 0 then diffCount (enc e) (enc model) else 0
          | none => 0⟩,
        ⟨"pieces-missing-from-model", gaps⟩,
        ⟨"calls-overlapped", if r.overlapping then ops.length else 0⟩ ]
  let race := ((atOnceOf sub second j).map (·.trace.length)).getD 0
  (fromReport ++ [({ name := "same-trace-reports", count := same } : Signal),
    ({ name := "reproduces-at-once", count := race } : Signal)]).filter (·.count > 0)

/-- Confidence from the signals: `need-info` is always `low`, since there
is nothing to act on yet; otherwise `high` with three or more signals,
`medium` with two and `low` with fewer. -/
def confidence (o : Outcome) (sig : List Signal) : String :=
  if o == .needInfo then "low"
  else if sig.length ≥ 3 then "high"
  else if sig.length == 2 then "medium"
  else "low"

/-- A key that is the same for reports with the same verdict and the same
trace, so duplicates can be grouped. -/
def groupKey (v : Verdict) (j : Json) : String :=
  let trace := (j.getObjValD "start").compress ++ "|" ++ (j.getObjValD "ops").compress ++
    "|" ++ (j.getObjValD "observed").compress
  s!"{v.name}-{String.ofList (Nat.toDigits 16 (hash trace).toNat)}"

/-- The machine-readable result for one report (`tribrach.triage.v1`). The
report's `source` is passed through so a router can answer the original
ticket. -/
def result {m : Model} (sub : Subject m) (j : Json) (same : Nat := 0)
    (second : Second m := fun _ => none) : Json :=
  let (v, why) := classify sub j second
  let sig := signals sub j same second
  let race := atOnceOf sub second j
  let id := (j.getObjValAs? String "id").toOption.getD "(no id)"
  let source : List (String × Json) :=
    match j.getObjVal? "source" with
    | .ok s => [("source", s)]
    | .error _ => []
  Json.mkObj ([
    ("format", Json.str resultFormat),
    ("report", Json.str id),
    ("model", Json.str sub.version),
    ("verdict", Json.str v.name),
    ("outcome", Json.str v.outcome.name),
    ("confidence", Json.mkObj [
      ("level", Json.str (confidence v.outcome sig)),
      ("signals", Json.arr (sig.map (fun g =>
        Json.mkObj [("name", Json.str g.name), ("count", toJson g.count)])).toArray)]),
    ("reason", Json.str why),
    -- A model gap lists each missing piece, a code bug each broken rule and
    -- a race the model misses each finding; other verdicts have one reason.
    ("evidence", toJson (if v == .modelGap || v == .codeBug || v == .raceNotModelled
      then why.splitOn "; " else [why])),
    ("group", Json.str (groupKey v j))] ++ source ++
    (race.map fun a => [("atOnce", Json.mkObj ([("variant", Json.str a.variant),
      ("problem", Json.str a.problem), ("trace", toJson a.trace)] ++
      (a.fix.map fun f => [("fix", Json.str f)]).getD []))]).getD [])

/-- Read a JSON array of reports and print one line each: plain text, or one
`tribrach.triage.v1` object per line with `json`. Returns 1 if any report's
`triage` field disagrees with its verdict (mismatches go to stderr in JSON
mode), and 2 if the file can't be read. -/
def runFile {m : Model} (sub : Subject m) (path : String) (json : Bool := false)
    (second : Second m := fun _ => none) : IO UInt32 := do
  let text ← IO.FS.readFile path
  match Json.parse text >>= fun j => j.getArr? with
  | .error e => do
    IO.eprintln s!"cannot read {path}: {e}"
    return 2
  | .ok arr => do
    let mut failures : Nat := 0
    let groups := arr.toList.map (fun j => groupKey (classify sub j second).1 j)
    for j in arr do
      let g := groupKey (classify sub j second).1 j
      let same := groups.count g - 1
      -- Read the id and expected verdict leniently, so malformed reports
      -- can still be listed and checked.
      let id := (j.getObjValAs? String "id").toOption.getD "(no id)"
      let want := (j.getObjValAs? String "triage").toOption
      let (t, why) := classify sub j second
      let mark := match want with
        | some w => if w == t.name then "ok  " else "FAIL"
        | none => "    "
      if mark == "FAIL" then
        failures := failures + 1
      if json then
        IO.println (result sub j same second).compress
        if mark == "FAIL" then
          IO.eprintln s!"FAIL {id}: {t.name}, expected {want.getD ""}"
      else
        let sig := signals sub j same second
        IO.println s!"{mark} {id}: {t.outcome.name}, {confidence t.outcome sig} confidence ({t.name}: {why})"
        if let some a := atOnceOf sub second j then
          for l in a.trace do IO.println s!"       {l}"
          if let some f := a.fix then IO.println s!"       fix: {f}"
    return (if failures == 0 then 0 else 1)

/-- A ready-made command line: `[--json] [reports.json]`. With a second
look (`Tribrach.TriageRaces`), reports are also replayed at once. -/
def main {m : Model} (sub : Subject m) (args : List String)
    (second : Second m := fun _ => none) : IO UInt32 :=
  let json := args.contains "--json"
  let rest := args.filter (· != "--json")
  runFile sub (rest.headD "reports.json") json second

end Triage
end Tribrach
