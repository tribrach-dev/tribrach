import Tribrach.Table
import Tribrach.Evidence

/-!
# Store run plans: what a runner executes and expects

A run plan (`tribrach.store-plan.v1`) is the SQL a runner executes against
a real store, step by step, with what must happen at each step. All the
decisions are in the plan, so a runner in any language is a thin executor:
it runs the steps, writes down what the store did (`tribrach.store-run.v1`),
and core's rules here say what that means as evidence.

A case has named sessions, each its own connection. A step runs on one
session and is one of:

* `sql`, with parameters, expecting `ok`, a refusal (core's reason and
  detail, plus the code and constraint the store must report), `rows` (a
  query's result, in order), or `blocks` (still waiting after a timeout);
* `await`, which waits for that session's blocked statement and expects
  its outcome;
* `begin`, `commit`, `rollback`;
* a `probe` the store's dialect knows how to ask (`locks`, `rewrite`,
  `invalidIndexes`), expecting a JSON value.

There are no loops or branches. Schedules, interleavings and search stay
upstream, in core's models.

A runner reports one observation per step it ran, and stops a case at the
first observation that disagrees. `outcome` reads a case's observations;
`Plan.evidence` turns a whole run into one evidence claim:

* a disagreement refutes it, with each case's first difference as the trace
  (`claim_refuted_iff`);
* otherwise a store or connection failure, or a missing observation, leaves
  it `unknown`: that says nothing about the rules;
* otherwise it is `tested` (`claim_tested_iff`), scoped to the store and
  server version, and never stronger (`claim_le_tested`).
-/

namespace Tribrach
namespace StorePlan

open Lean (Json ToJson toJson)
open Evidence

/-! ## Plans -/

inductive Expect where
  | ok
  /-- Refused: core's refusal, and what the store must report for it. -/
  | refused (refusal : Table.Refusal) (code : String) (constraint : Option String)
  /-- The statement is still waiting after `timeoutMs`. -/
  | blocks (timeoutMs : Nat)
  /-- A query's rows, in order, as JSON objects. -/
  | rows (rows : List Json)
  /-- A probe's answer. -/
  | value (v : Json)
  deriving BEq

/-- The probes a dialect can answer. -/
def probes : List String := ["locks", "rewrite", "invalidIndexes"]

inductive Action where
  | sql (text : String) (params : List Json := [])
  /-- Wait for this session's blocked statement to finish. -/
  | await
  | begin | commit | rollback
  | probe (name : String) (args : List Json := [])
  deriving BEq

structure Step where
  session : String := "main"
  action : Action
  expect : Expect := .ok

structure Case where
  id : String
  about : String
  sessions : List String := ["main"]
  steps : List Step

/-- The claim a plan's run supports. -/
structure ClaimSpec where
  section_ : String
  subject : String
  statement : String

structure Plan where
  store : String
  dialect : String
  /-- Server versions the plan was made for, such as `>=13 <18`. -/
  servers : String
  /-- Where its cases came from, such as a core file and revision. -/
  source : Option String := none
  claim : ClaimSpec
  /-- Statements that create the schema, run before each case. -/
  setup : List String
  cases : List Case

/-! ## What a runner saw -/

inductive Observed where
  | ok
  | refused (code : String) (constraint : Option String)
  | blocked
  | rows (rows : List Json)
  | value (v : Json)
  /-- The store or the connection failed in a way the plan didn't expect. -/
  | failed (message : String)
  deriving BEq

/-- Whether an observation is what the step expected. Core's refusal reason
is the plan's to know: the runner reports only the store's code and
constraint. -/
def agrees : Expect → Observed → Bool
  | .ok, .ok => true
  | .refused _ code k, .refused code' k' => code == code' && k == k'
  | .blocks _, .blocked => true
  | .rows rs, .rows rs' => rs == rs'
  | .value v, .value v' => v == v'
  | _, _ => false

/-- A runner's report: the server it ran on, and each case's observations. -/
structure Run where
  server : String
  cases : List (String × List Observed)

inductive Outcome where
  | ok
  | differs (step : Nat) (want got : Json)
  | error (step : Nat) (message : String)
  deriving BEq

def Expect.toJson : Expect → Json
  | .ok => Json.str "ok"
  | .refused r code k => Json.mkObj ([("refused", Json.mkObj [("reason", Json.str r.reason), ("detail", Json.str r.detail)]),
      ("code", Json.str code)] ++ (k.map (fun k => [("constraint", Json.str k)])).getD [])
  | .blocks ms => Json.mkObj [("blocks", Lean.toJson ms)]
  | .rows rs => Json.mkObj [("rows", Json.arr rs.toArray)]
  | .value v => Json.mkObj [("value", v)]

def Observed.toJson : Observed → Json
  | .ok => Json.str "ok"
  | .refused code k => Json.mkObj ([("refused", Json.mkObj ([("code", Json.str code)] ++
      (k.map (fun k => [("constraint", Json.str k)])).getD []))])
  | .blocked => Json.str "blocked"
  | .rows rs => Json.mkObj [("rows", Json.arr rs.toArray)]
  | .value v => Json.mkObj [("value", v)]
  | .failed m => Json.mkObj [("failed", Json.str m)]

/-- A case's outcome from its observations, walking the steps in order
(numbered from 1). The first failure is an error, the first disagreement a
difference; a step with no observation, before either, is an error. -/
def outcomeFrom (n : Nat) : List Step → List Observed → Outcome
  | [], _ => .ok
  | _ :: _, [] => .error n "no observation"
  | s :: ss, o :: os =>
    match o with
    | .failed m => .error n m
    | _ => if agrees s.expect o then outcomeFrom (n + 1) ss os else .differs n s.expect.toJson o.toJson

def outcome (c : Case) (obs : List Observed) : Outcome := outcomeFrom 1 c.steps obs

def Outcome.render (id : String) : Outcome → String
  | .ok => s!"{id}: ok"
  | .differs n w g => s!"{id}: step {n} wanted {w.compress}, got {g.compress}"
  | .error n m => s!"{id}: step {n} failed: {m}"

def Outcome.isDiffers : Outcome → Bool | .differs .. => true | _ => false
def Outcome.isOk : Outcome → Bool | .ok => true | _ => false

/-- Every case's outcome; a case the run left out is an error. -/
def Plan.outcomes (p : Plan) (r : Run) : List (String × Outcome) :=
  p.cases.map fun c => (c.id, match r.cases.find? (·.1 == c.id) with
    | some (_, obs) => outcome c obs
    | none => .error 0 "not run")

/-- The level a run supports. -/
def levelOf (os : List Outcome) : Level :=
  if os.any Outcome.isDiffers then .refuted
  else if os.all Outcome.isOk then .tested
  else .unknown

/-- **The evidence a run is**: one claim for the plan. -/
def Plan.evidence (p : Plan) (r : Run) : Claim :=
  let os := p.outcomes r
  let level := levelOf (os.map (·.2))
  let trace := match level with
    | .refuted => (os.filter (·.2.isDiffers)).map fun (id, o) => o.render id
    | .unknown => (os.filter (!·.2.isOk)).map fun (id, o) => o.render id
    | _ => []
  { subject := p.claim.subject, statement := p.claim.statement, level
    source := s!"{p.store} run plan ({p.dialect})"
    scope := some s!"{p.cases.length} cases on {r.server}", trace }

/-- Plans and their runs as one report, a section per claim's section. -/
def report (title : String) (runs : List (Plan × Run)) : Report :=
  let names := (runs.map (·.1.claim.section_)).eraseDups
  { title, sections := names.map fun n =>
      { name := n, claims := (runs.filter (·.1.claim.section_ == n)).map fun (p, r) => p.evidence r } }

/-! ## What the rules guarantee -/

theorem levelOf_refuted_iff (os : List Outcome) : levelOf os = .refuted ↔ os.any Outcome.isDiffers = true := by
  unfold levelOf
  constructor
  · intro h
    split at h
    · assumption
    · split at h <;> cases h
  · intro h; simp [h]

theorem levelOf_tested_iff (os : List Outcome) : levelOf os = .tested ↔ os.all Outcome.isOk = true := by
  unfold levelOf
  constructor
  · intro h
    split at h
    · cases h
    · split at h
      · assumption
      · cases h
  · intro h
    have : os.any Outcome.isDiffers = false := by
      simp only [List.any_eq_false]
      intro o ho
      have := List.all_eq_true.mp h o ho
      cases o <;> simp_all [Outcome.isOk, Outcome.isDiffers]
    simp [this, h]

/-- **A disagreement refutes the claim**, and nothing else does: a store
failure is not evidence against the rules. -/
theorem claim_refuted_iff (p : Plan) (r : Run) :
    (p.evidence r).level = .refuted ↔ (p.outcomes r).any (·.2.isDiffers) = true := by
  simp only [Plan.evidence]
  rw [levelOf_refuted_iff]
  simp [List.any_map, Function.comp_def]

/-- **Tested means every case ran and agreed.** -/
theorem claim_tested_iff (p : Plan) (r : Run) :
    (p.evidence r).level = .tested ↔ (p.outcomes r).all (·.2.isOk) = true := by
  simp only [Plan.evidence]
  rw [levelOf_tested_iff]
  simp [List.all_map, Function.comp_def]

/-- **A run is never more than tested**: running SQL checks the cases it
ran, not the rules in general. -/
theorem claim_le_tested (p : Plan) (r : Run) : (p.evidence r).level.rank ≤ Level.tested.rank := by
  simp only [Plan.evidence, levelOf]
  split
  · simp [Level.rank]
  · split <;> simp [Level.rank]

/-! ## JSON -/

def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray

def Action.toJson : Action → Json
  | .sql t ps => Json.mkObj ([("sql", Json.str t)] ++ (if ps.isEmpty then [] else [("params", Json.arr ps.toArray)]))
  | .await => Json.mkObj [("await", Json.bool true)]
  | .begin => Json.mkObj [("begin", Json.bool true)]
  | .commit => Json.mkObj [("commit", Json.bool true)]
  | .rollback => Json.mkObj [("rollback", Json.bool true)]
  | .probe n args => Json.mkObj ([("probe", Json.str n)] ++ (if args.isEmpty then [] else [("args", Json.arr args.toArray)]))

def Step.toJson (s : Step) : Json :=
  (Json.mkObj [("session", Json.str s.session), ("expect", s.expect.toJson)]).mergeObj s.action.toJson

def Case.toJson (c : Case) : Json :=
  Json.mkObj [("id", Json.str c.id), ("about", Json.str c.about), ("sessions", strs c.sessions),
    ("steps", Json.arr (c.steps.map Step.toJson).toArray)]

def Plan.toJson (p : Plan) : Json :=
  Json.mkObj ([("format", Json.str "tribrach.store-plan.v1"), ("store", Json.str p.store),
    ("dialect", Json.str p.dialect), ("servers", Json.str p.servers)] ++
    (p.source.map (fun s => [("source", Json.str s)])).getD [] ++
    [("claim", Json.mkObj [("section", Json.str p.claim.section_), ("subject", Json.str p.claim.subject),
      ("statement", Json.str p.claim.statement)]),
     ("setup", strs p.setup), ("cases", Json.arr (p.cases.map Case.toJson).toArray)])

def Run.toJson (r : Run) : Json :=
  Json.mkObj [("format", Json.str "tribrach.store-run.v1"), ("server", Json.str r.server),
    ("cases", Json.arr (r.cases.map fun (id, os) => Json.mkObj [("id", Json.str id),
      ("observed", Json.arr (os.map Observed.toJson).toArray)]).toArray)]

def Outcome.toJson : Outcome → Json
  | .ok => Json.mkObj [("outcome", Json.str "ok")]
  | .differs n w g => Json.mkObj [("outcome", Json.str "differs"), ("step", Lean.toJson n), ("want", w), ("got", g)]
  | .error n m => Json.mkObj [("outcome", Json.str "error"), ("step", Lean.toJson n), ("message", Json.str m)]

def optStr (j : Json) (k : String) : Option String := (j.getObjValAs? String k).toOption

def Expect.fromJson? (j : Json) : Except String Expect := do
  if j == Json.str "ok" then return .ok
  if let .ok r := j.getObjVal? "refused" then
    return .refused ⟨← r.getObjValAs? String "reason", ← r.getObjValAs? String "detail"⟩
      (← j.getObjValAs? String "code") (optStr j "constraint")
  if let .ok ms := j.getObjValAs? Nat "blocks" then return .blocks ms
  if let .ok rs := j.getObjValAs? (Array Json) "rows" then return .rows rs.toList
  if let .ok v := j.getObjVal? "value" then return .value v
  throw s!"unknown expectation {j.compress}"

def Observed.fromJson? (j : Json) : Except String Observed := do
  if j == Json.str "ok" then return .ok
  if j == Json.str "blocked" then return .blocked
  if let .ok r := j.getObjVal? "refused" then return .refused (← r.getObjValAs? String "code") (optStr r "constraint")
  if let .ok rs := j.getObjValAs? (Array Json) "rows" then return .rows rs.toList
  if let .ok v := j.getObjVal? "value" then return .value v
  if let .ok m := j.getObjValAs? String "failed" then return .failed m
  throw s!"unknown observation {j.compress}"

def Action.fromJson? (j : Json) : Except String Action := do
  if let .ok t := j.getObjValAs? String "sql" then
    return .sql t ((j.getObjValAs? (Array Json) "params").toOption.getD #[]).toList
  if let .ok n := j.getObjValAs? String "probe" then
    if !probes.contains n then throw s!"unknown probe {n}"
    return .probe n ((j.getObjValAs? (Array Json) "args").toOption.getD #[]).toList
  for (k, a) in [("await", Action.await), ("begin", .begin), ("commit", .commit), ("rollback", .rollback)] do
    if (j.getObjVal? k).toOption.isSome then return a
  throw s!"a step needs sql, await, begin, commit, rollback or probe: {j.compress}"

def Plan.fromJson? (j : Json) : Except String Plan := do
  let fmt ← j.getObjValAs? String "format"
  if fmt != "tribrach.store-plan.v1" then throw s!"format {fmt}, want tribrach.store-plan.v1"
  let c ← j.getObjVal? "claim"
  let cases ← (← j.getObjValAs? (Array Json) "cases").toList.mapM fun cj => do
    let sessions := ((cj.getObjValAs? (Array String) "sessions").toOption.getD #["main"]).toList
    let steps ← (← cj.getObjValAs? (Array Json) "steps").toList.mapM fun sj => do
      let session := (optStr sj "session").getD "main"
      if !sessions.contains session then throw s!"step on unknown session {session}"
      return ({ session, action := ← Action.fromJson? sj,
                expect := ← Expect.fromJson? ((sj.getObjVal? "expect").toOption.getD (Json.str "ok")) } : Step)
    return ({ id := ← cj.getObjValAs? String "id", about := ← cj.getObjValAs? String "about", sessions, steps } : Case)
  let ids := cases.map (·.id)
  if let some d := ids.find? (fun i => (ids.filter (· == i)).length > 1) then throw s!"case {d} appears twice"
  return { store := ← j.getObjValAs? String "store", dialect := ← j.getObjValAs? String "dialect"
           servers := ← j.getObjValAs? String "servers", source := optStr j "source"
           claim := ⟨← c.getObjValAs? String "section", ← c.getObjValAs? String "subject", ← c.getObjValAs? String "statement"⟩
           setup := (← j.getObjValAs? (Array String) "setup").toList, cases }

def Run.fromJson? (j : Json) : Except String Run := do
  let fmt ← j.getObjValAs? String "format"
  if fmt != "tribrach.store-run.v1" then throw s!"format {fmt}, want tribrach.store-run.v1"
  return { server := ← j.getObjValAs? String "server"
           cases := ← (← j.getObjValAs? (Array Json) "cases").toList.mapM fun cj => do
             return (← cj.getObjValAs? String "id", ← (← cj.getObjValAs? (Array Json) "observed").toList.mapM Observed.fromJson?) }

end StorePlan
end Tribrach
