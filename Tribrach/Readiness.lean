import Tribrach.Evidence

/-!
# Readiness: what a change needs, against the evidence it has

An evidence report (`Tribrach.Evidence`) says what is known about each
claim, and how strongly. A deployment decision needs more: which claims
must hold, how strongly, and what happens when one doesn't. A readiness
spec (`tribrach.readiness-spec.v1`) lists the **obligations** of a change
(a migration, a release): each names the claims that discharge it, by
`Claim.key`, and the weakest level it accepts. `evaluate` reads the
obligations against any number of reports (core's own, an adapter's, a
runtime preflight's) and writes a `tribrach.readiness.v1` verdict.

The rules, each proved below:

* an obligation's level is the weakest of its claims, never better
  (`Obligation.level_le`): a passing test beside an unproved liveness
  claim doesn't make it proved;
* a refuted claim blocks its obligation (`refuted_blocks`), and a blocked
  or unresolved mandatory obligation makes the change not ready
  (`not_ready_of_open`);
* a missing claim is unresolved, never met (`missing_unresolved`);
* the verdict is `ready` only when every mandatory obligation is met
  (`ready_iff`).

Every `assumed` claim in the reports is listed, used or not, so an
environmental assumption stays visible; a verdict that rests on one is
`ready-assuming`. Each finding keeps its claim's source and scope and
the report's provenance (commit, core revision, tools).
-/

namespace Tribrach
namespace Readiness

open Lean (Json)
open Evidence

/-- What an obligation is about. Safety, compatibility, recovery,
liveness and operations are different obligations and are reported
apart. -/
inductive Kind where
  | safety
  | compatibility
  | recovery
  | liveness
  | operations
  deriving DecidableEq, Repr

def Kind.name : Kind → String
  | .safety => "safety" | .compatibility => "compatibility" | .recovery => "recovery"
  | .liveness => "liveness" | .operations => "operations"

def Kind.all : List Kind := [.safety, .compatibility, .recovery, .liveness, .operations]

def Kind.ofName? (s : String) : Option Kind := Kind.all.find? (·.name == s)

structure Obligation where
  id : String
  kind : Kind
  statement : String
  /-- Keys (`Claim.key`) of the claims that together discharge it. -/
  claims : List String
  /-- The weakest level each of those claims may have. -/
  needs : Level
  /-- An optional obligation is reported but doesn't decide readiness. -/
  mandatory : Bool := true

structure Spec where
  title : String
  obligations : List Obligation

inductive Status where
  | met
  /-- Every claim is there and strong enough, but some are `assumed`. -/
  | metAssuming
  /-- A claim is refuted. -/
  | blocked
  /-- A claim is missing or weaker than the obligation needs. -/
  | unresolved
  deriving DecidableEq, Repr

def Status.name : Status → String
  | .met => "met" | .metAssuming => "met-assuming" | .blocked => "blocked" | .unresolved => "unresolved"

/-- A claim as found in one of the reports. -/
structure Found where
  key : String
  claim : Claim
  /-- The report it came from. -/
  report : String

/-- Every claim of every report, with its key and report. A key in two
reports is taken from the first. -/
def gather (reports : List Report) : List Found :=
  reports.flatMap fun r => r.keyed.map fun (k, c) => ⟨k, c, r.title⟩

def find (fs : List Found) (k : String) : Option Found := fs.find? (·.key == k)

structure Result where
  obligation : Obligation
  /-- The claims found, in the obligation's order. -/
  found : List Found
  /-- Keys no report has. -/
  missing : List String
  /-- The weakest found claim, or `unknown` when a claim is missing or
  none is listed. -/
  level : Level
  status : Status

/-- The weakest of an obligation's claims: `unknown` when one is missing
or it lists none. -/
def obligationLevel (found : List Found) (missing : List String) : Level :=
  if missing.isEmpty && !found.isEmpty then Level.all (found.map (·.claim.level)) else
    if found.any (·.claim.level == .refuted) then .refuted else .unknown

def statusOf (o : Obligation) (found : List Found) (missing : List String) : Status :=
  if found.any (·.claim.level == .refuted) then .blocked
  else if !missing.isEmpty || found.isEmpty then .unresolved
  else if (obligationLevel found missing).rank < o.needs.rank then .unresolved
  else if found.any (·.claim.level == .assumed) then .metAssuming
  else .met

def evaluateOne (fs : List Found) (o : Obligation) : Result :=
  let found := o.claims.filterMap (find fs)
  let missing := o.claims.filter fun k => (find fs k).isNone
  { obligation := o, found, missing, level := obligationLevel found missing, status := statusOf o found missing }

inductive Verdict where
  | ready
  /-- Every mandatory obligation is met, some only by assumed claims. -/
  | readyAssuming
  | notReady
  deriving DecidableEq, Repr

def Verdict.name : Verdict → String
  | .ready => "ready" | .readyAssuming => "ready-assuming" | .notReady => "not-ready"

def Result.open (r : Result) : Bool := r.obligation.mandatory && (r.status == .blocked || r.status == .unresolved)

def verdictOf (rs : List Result) : Verdict :=
  if rs.any Result.open then .notReady
  else if rs.any (fun r => r.obligation.mandatory && r.status == .metAssuming) then .readyAssuming
  else .ready

structure Assessment where
  spec : Spec
  reports : List Report
  results : List Result
  verdict : Verdict
  /-- Every `assumed` claim in the reports, used by an obligation or not. -/
  assumptions : List Found

def evaluate (spec : Spec) (reports : List Report) : Assessment :=
  let fs := gather reports
  let results := spec.obligations.map (evaluateOne fs)
  { spec, reports, results, verdict := verdictOf results, assumptions := fs.filter (·.claim.level == .assumed) }

/-! ## What the rules guarantee -/

/-- **An obligation is never stronger than its weakest claim.** -/
theorem Obligation.level_le (found : List Found) (missing : List String) (f : Found) (hf : f ∈ found) :
    (obligationLevel found missing).rank ≤ f.claim.level.rank := by
  unfold obligationLevel
  split
  · exact all_le _ _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
  · split
    · simp [Level.rank]
    · rename_i hno
      have : f.claim.level ≠ .refuted := fun h => hno (List.any_eq_true.mpr ⟨f, hf, by simp [h]⟩)
      cases hl : f.claim.level <;> simp_all [Level.rank]

/-- **A refuted claim blocks its obligation.** -/
theorem refuted_blocks (o : Obligation) (found : List Found) (missing : List String) (f : Found)
    (hf : f ∈ found) (hr : f.claim.level = .refuted) : statusOf o found missing = .blocked := by
  have : found.any (·.claim.level == .refuted) = true := List.any_eq_true.mpr ⟨f, hf, by simp [hr]⟩
  simp [statusOf, this]

/-- **A missing claim leaves its obligation unresolved**, unless another
of its claims is refuted. -/
theorem missing_unresolved (o : Obligation) (found : List Found) (missing : List String) (k : String)
    (hk : k ∈ missing) (hno : found.any (·.claim.level == .refuted) = false) :
    statusOf o found missing = .unresolved := by
  have : missing.isEmpty = false := by cases missing <;> simp_all
  simp [statusOf, hno, this]

/-- **A blocked or unresolved mandatory obligation means not ready.** -/
theorem not_ready_of_open (rs : List Result) (r : Result) (hr : r ∈ rs) (ho : r.open = true) :
    verdictOf rs = .notReady := by
  have : rs.any Result.open = true := List.any_eq_true.mpr ⟨r, hr, ho⟩
  simp [verdictOf, this]

/-- **Ready means every mandatory obligation is met**, with no assumed
claim among them. -/
theorem ready_iff (rs : List Result) :
    verdictOf rs = .ready ↔ ∀ r ∈ rs, r.obligation.mandatory = true → r.status = .met := by
  unfold verdictOf
  constructor
  · intro h r hr hm
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hopen hass
        simp only [List.any_eq_true, not_exists, not_and] at hopen hass
        have h1 := hopen r hr
        have h2 := hass r hr
        simp only [Result.open, hm, Bool.true_and, Bool.or_eq_true, beq_iff_eq] at h1
        simp only [hm, Bool.true_and, beq_iff_eq] at h2
        cases hs : r.status <;> simp_all
  · intro h
    have hopen : rs.any Result.open = false := by
      simp only [List.any_eq_false]
      intro r hr
      cases hm : r.obligation.mandatory
      · simp [Result.open, hm]
      · simp [Result.open, hm, h r hr hm]
    have hass : rs.any (fun r => r.obligation.mandatory && r.status == .metAssuming) = false := by
      simp only [List.any_eq_false]
      intro r hr
      cases hm : r.obligation.mandatory
      · simp
      · simp [h r hr hm]
    simp [hopen, hass]

/-! ## Reading a spec -/

def specFromJson? (j : Json) : Except String Spec := do
  let fmt ← j.getObjValAs? String "format"
  if fmt != "tribrach.readiness-spec.v1" then throw s!"format {fmt}, want tribrach.readiness-spec.v1"
  let os ← j.getObjValAs? (Array Json) "obligations"
  let obligations ← os.toList.mapM fun o => do
    let kn ← o.getObjValAs? String "kind"
    let some kind := Kind.ofName? kn | throw s!"unknown kind {kn}"
    let ln ← o.getObjValAs? String "needs"
    let some needs := Level.ofName? ln | throw s!"unknown level {ln}"
    return { id := ← o.getObjValAs? String "id", kind, statement := ← o.getObjValAs? String "statement"
             claims := (← o.getObjValAs? (Array String) "claims").toList, needs
             mandatory := (o.getObjValAs? Bool "mandatory").toOption.getD true : Obligation }
  let ids := obligations.map (·.id)
  if let some d := ids.find? (fun i => (ids.filter (· == i)).length > 1) then throw s!"obligation {d} appears twice"
  return { title := ← j.getObjValAs? String "title", obligations }

def Obligation.toJson (o : Obligation) : Json :=
  Json.mkObj [("id", Json.str o.id), ("kind", Json.str o.kind.name), ("statement", Json.str o.statement),
    ("claims", strs o.claims), ("needs", Json.str o.needs.name), ("mandatory", Json.bool o.mandatory)]

def Spec.toJson (s : Spec) : Json :=
  Json.mkObj [("format", Json.str "tribrach.readiness-spec.v1"), ("title", Json.str s.title),
    ("obligations", Json.arr (s.obligations.map Obligation.toJson).toArray)]

def readSpec (path : String) : IO Spec := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  match specFromJson? j with
  | .ok s => pure s
  | .error e => throw (IO.userError s!"TR0701 {path} isn't a tribrach.readiness-spec.v1 file: {e}; Lean: Tribrach.Readiness.specFromJson?; fix: see schema/readiness-spec.schema.json")

def provenanceFromJson? (j : Json) : Option Provenance := do
  let p ← (j.getObjVal? "provenance").toOption
  let tools := match p.getObjVal? "tools" with
    | .ok (.obj kvs) => kvs.toList.filterMap fun (k, v) => match v with | .str s => some (k, s) | _ => none
    | _ => []
  return { commit := (p.getObjValAs? String "commit").toOption, core := (p.getObjValAs? String "core").toOption
           lean := ((p.getObjValAs? String "lean").toOption).getD "", tools }

/-- Read an evidence report, with its provenance. -/
def readEvidence (path : String) : IO Report := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  match Report.fromJson? j with
  | .ok r => pure { r with provenance := provenanceFromJson? j }
  | .error e => throw (IO.userError s!"TR0602 {path} isn't a tribrach.evidence.v1 report: {e}; Lean: Tribrach.Evidence.Report.fromJson?; fix: write it with `lake exe report --json`")

/-! ## Writing the assessment -/

def Found.toJson (f : Found) : Json :=
  Json.mkObj ([("key", Json.str f.key), ("level", Json.str f.claim.level.name),
    ("statement", Json.str f.claim.statement), ("source", Json.str f.claim.source), ("report", Json.str f.report)] ++
    (f.claim.scope.map (fun s => [("scope", Json.str s)])).getD [] ++
    (f.claim.contract.map (fun s => [("contract", Json.str s)])).getD [] ++
    (f.claim.revision.map (fun n => [("revision", (n : Json))])).getD [] ++
    (if f.claim.trace.isEmpty then [] else [("trace", strs f.claim.trace)]))

def Result.toJson (r : Result) : Json :=
  Json.mkObj [("id", Json.str r.obligation.id), ("kind", Json.str r.obligation.kind.name),
    ("statement", Json.str r.obligation.statement), ("mandatory", Json.bool r.obligation.mandatory),
    ("needs", Json.str r.obligation.needs.name), ("level", Json.str r.level.name),
    ("status", Json.str r.status.name), ("claims", Json.arr (r.found.map Found.toJson).toArray),
    ("missing", strs r.missing)]

def reportJson (r : Report) : Json :=
  Json.mkObj ([("title", Json.str r.title), ("level", Json.str r.level.name)] ++
    (r.provenance.map (fun p => [("provenance", p.toJson)])).getD [])

/-- Why the verdict is what it is, one line per open obligation. -/
def Assessment.reasons (a : Assessment) : List String :=
  a.results.filterMap fun r =>
    if r.open then
      some (match r.status with
        | .blocked => s!"{r.obligation.id}: refuted by {", ".intercalate ((r.found.filter (·.claim.level == .refuted)).map (·.key))}"
        | _ => if r.missing.isEmpty then s!"{r.obligation.id}: {r.level.name}, needs {r.obligation.needs.name}"
               else s!"{r.obligation.id}: no evidence for {", ".intercalate r.missing}")
    else none

def Assessment.toJson (a : Assessment) : Json :=
  Json.mkObj [("format", Json.str "tribrach.readiness.v1"), ("title", Json.str a.spec.title),
    ("verdict", Json.str a.verdict.name), ("reasons", strs a.reasons),
    ("reports", Json.arr (a.reports.map reportJson).toArray),
    ("obligations", Json.arr (a.results.map Result.toJson).toArray),
    ("assumptions", Json.arr (a.assumptions.map Found.toJson).toArray)]

def Assessment.render (a : Assessment) : String :=
  let cell (s : String) := s.replace "|" "\\|"
  let upper (s : String) := s.toUpper
  let verdict := match a.verdict with
    | .ready => "READY"
    | .readyAssuming => "READY, ASSUMING the assumptions below"
    | .notReady => "NOT READY"
  let part (k : Kind) : List String :=
    let rs := a.results.filter (·.obligation.kind == k)
    if rs.isEmpty then [] else
      [s!"## {k.name.capitalize}", "", "| Status | Level | Obligation | Evidence |", "| --- | --- | --- | --- |"] ++
      rs.map (fun r =>
        let ev := (r.found.map fun f => s!"{f.claim.level.name}: {f.claim.source}{(f.claim.scope.map (s!" ({·})")).getD ""}") ++
          r.missing.map (s!"missing: {·}")
        s!"| {upper r.status.name}{if r.obligation.mandatory then "" else " (optional)"} | {upper r.level.name} | {cell r.obligation.statement} (needs {r.obligation.needs.name}) | {cell ("; ".intercalate ev)} |") ++ [""]
  let lines := [s!"# Readiness: {a.spec.title}", "", s!"Verdict: **{verdict}**.", ""] ++
    (a.reasons.map (s!"- {·}")) ++ (if a.reasons.isEmpty then [] else [""]) ++
    Kind.all.flatMap part ++
    (let refuted := (a.results.flatMap (·.found)).filter (fun f => f.claim.level == .refuted && !f.claim.trace.isEmpty)
     if refuted.isEmpty then [] else
      ["## Counterexamples", ""] ++
      refuted.flatMap (fun f => [s!"{f.claim.statement} ({f.key}, {f.report}):", ""] ++
        (f.claim.trace.zipIdx.map fun (t, i) => s!"{i + 1}. {t}") ++ [""])) ++
    (if a.assumptions.isEmpty then [] else
      ["## Assumptions", "", "Nothing here establishes these; the verdict rests on them where an obligation uses one.", ""] ++
      a.assumptions.map (fun f => s!"- {f.claim.statement} ({f.claim.source})") ++ [""]) ++
    ["## Evidence", ""] ++
    a.reports.map (fun r =>
      let p := (r.provenance.map fun p =>
        let parts := (p.commit.map (s!"commit {·}")).toList ++ (p.core.map (s!"core {·}")).toList ++
          (if p.lean.isEmpty then [] else [s!"Lean {p.lean}"]) ++ p.tools.map (fun (n, v) => s!"{n} {v}")
        if parts.isEmpty then "" else s!" ({", ".intercalate parts})").getD " (no provenance)"
      s!"- {r.title}: {r.level.name}{p}") ++ [""]
  "\n".intercalate lines

/-- `report ready SPEC.json REPORT.json… [--json] [--strict]`: exits 0
when ready, 1 when not (or, with `--strict`, when ready only by
assumption). -/
def main (args : List String) : IO UInt32 := do
  let json := args.contains "--json"
  let strict := args.contains "--strict"
  let paths := args.filter (fun a => a != "--json" && a != "--strict")
  let specPath :: reportPaths := paths
    | IO.eprintln "usage: report ready SPEC.json REPORT.json... [--json] [--strict]"; return 2
  if reportPaths.isEmpty then
    IO.eprintln "TR0702 no evidence reports given, so no obligation can be met; Lean: Tribrach.Readiness.main; fix: pass the tribrach.evidence.v1 reports the obligations name"
    return 2
  let spec ← readSpec specPath
  let reports ← reportPaths.mapM readEvidence
  let a := evaluate spec reports
  if json then IO.println a.toJson.pretty else IO.print a.render
  return match a.verdict with
    | .ready => 0
    | .readyAssuming => if strict then 1 else 0
    | .notReady => 1

end Readiness
end Tribrach
