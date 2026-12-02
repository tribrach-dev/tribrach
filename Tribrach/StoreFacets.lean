import Tribrach.Evidence

/-!
# Store facets

Facets (`tribrach.store-facets.v1`) name the operational properties of a
schema change that matter: whether it rewrites the table, the lock it takes,
whether a constraint is validated in place, whether an index builds online.
A facets file holds three things, all data:

* `facets`: an id, the statement a claim makes about it, and the safer form
  when there is one;
* `rules`: a catalog for when no database is at hand. A rule matches a
  statement by keywords in order, for a store and a range of major server
  versions, and gives a value for each facet it touches;
* `linters`: for an existing migration linter, where its machine-readable
  report keeps each finding's file, line, rule and message, and which facets
  each of its rules is about.

`Linter.read` reads a linter's report into findings, and `Linter.claims`
turns them into evidence claims, one per facet the linter covers and file it
checked: `refuted` when a finding in that file is about the facet, `tested`
when none is. So a project's current linter becomes evidence and Tribrach
adds no linter of its own. Run-plan probes (`Tribrach.StorePlan`) are the
empirical check, and test the catalog.

Core holds the format, the reading rules and neutral cases. Facet content
and real tools' mappings live in `tribrach-data`; importers that read a
tool's output live in the language instruments and pass
`tests/conformance/store-facets.json`.
-/

namespace Tribrach
namespace StoreFacets

open Lean

structure Facet where
  id : String
  /-- What a `tested` claim says about a file, in plain English. -/
  statement : String
  /-- The safer way to make the change, when there is one. -/
  safer : Option String := none
  deriving ToJson, FromJson, Repr, BEq

/-- A facet's value for a statement, such as a lock mode or `yes`. -/
structure FacetValue where
  facet : String
  value : String
  deriving ToJson, FromJson, Repr, BEq

/-- A catalog rule. `keywords` match a statement when they appear in order,
ignoring case and runs of whitespace, and none of `excluding` appears. Server versions are majors, `since`
inclusive and `before` exclusive. -/
structure Rule where
  id : String
  store : String
  since : Option Nat := none
  before : Option Nat := none
  keywords : List String
  excluding : List String := []
  values : List FacetValue
  deriving ToJson, FromJson, Repr, BEq

/-- Where a linter's report keeps its findings. `findings` is the dotted
path to the array (empty when the report is the array); the others are
dotted paths inside one finding. -/
structure ReportShape where
  findings : String := ""
  file : String
  line : String
  rule : String
  message : String
  deriving ToJson, FromJson, Repr, BEq

structure LinterRule where
  rule : String
  facets : List String
  deriving ToJson, FromJson, Repr, BEq

structure Linter where
  tool : String
  /-- The tool versions the mapping was made for. -/
  versions : String
  store : String
  report : ReportShape
  rules : List LinterRule
  deriving ToJson, FromJson, Repr, BEq

end StoreFacets

structure StoreFacets where
  facets : List StoreFacets.Facet
  rules : List StoreFacets.Rule
  linters : List StoreFacets.Linter
  deriving Lean.ToJson, Lean.FromJson, Repr, BEq

namespace StoreFacets

open Lean (Json)
open Evidence

def format : String := "tribrach.store-facets.v1"

/-! ## The catalog -/

/-- A statement in upper case with runs of whitespace as one space. -/
def normalize (s : String) : String :=
  " ".intercalate (((s.toUpper.map fun c => if c.isWhitespace then ' ' else c).splitOn " ").filter (!·.isEmpty))

/-- Whether `keywords` appear in `s` in order, not overlapping. -/
def inOrder (s : String) : List String → Bool
  | [] => true
  | k :: ks =>
    match s.splitOn (normalize k) with
    | _ :: rest@(_ :: _) => inOrder ("".intercalate rest) ks
    | _ => false

def Rule.matches (r : Rule) (store : String) (major : Nat) (stmt : String) : Bool :=
  r.store == store && r.since.all (· ≤ major) && r.before.all (major < ·) &&
    inOrder (normalize stmt) r.keywords && !r.excluding.any (fun k => inOrder (normalize stmt) [k])

/-- The catalog's facet values for a statement, from every matching rule in
order. -/
def classify (fs : StoreFacets) (store : String) (major : Nat) (stmt : String) : List (String × List FacetValue) :=
  (fs.rules.filter (·.matches store major stmt)).map fun r => (r.id, r.values)

/-! ## Reading a linter's report -/

structure Finding where
  file : String
  line : Nat
  rule : String
  message : String
  deriving Repr, BEq

def at? (j : Json) (path : String) : Option Json :=
  if path.isEmpty then some j
  else (path.splitOn ".").foldlM (fun j k => (j.getObjVal? k).toOption) j

def Linter.read (l : Linter) (report : Json) : Except String (List Finding) := do
  let some arr := at? report l.report.findings | throw s!"{l.tool} report has no {l.report.findings}"
  let some items := (arr.getArr?).toOption | throw s!"{l.tool} report: findings are not an array"
  items.toList.mapM fun f => do
    let str (what path : String) : Except String String :=
      match at? f path with
      | some (.str s) => pure s
      | _ => throw s!"{l.tool} finding has no {what} at {path}"
    let line ← match at? f l.report.line with
      | some j => match j.getNat? with
        | .ok n => pure n
        | .error _ => throw s!"{l.tool} finding has no line at {l.report.line}"
      | none => throw s!"{l.tool} finding has no line at {l.report.line}"
    return ⟨← str "file" l.report.file, line, ← str "rule" l.report.rule, ← str "message" l.report.message⟩

/-- The facets a linter rule is about. -/
def Linter.facetsOf (l : Linter) (rule : String) : List String :=
  ((l.rules.find? (·.rule == rule)).map (·.facets)).getD []

/-- The facets a linter covers, in the facets file's order. -/
def Linter.covers (fs : StoreFacets) (l : Linter) : List Facet :=
  fs.facets.filter fun f => l.rules.any (·.facets.contains f.id)

/-- Findings in a file about a facet. -/
def Linter.hits (l : Linter) (findings : List Finding) (facet file : String) : List Finding :=
  findings.filter fun f => f.file == file && (l.facetsOf f.rule).contains facet

/-- The claim for one facet and file. -/
def Linter.claimFor (l : Linter) (version : String) (findings : List Finding) (facet : Facet) (file : String) : Claim :=
  let hits := l.hits findings facet.id file
  { subject := file, statement := facet.statement
    level := if hits.isEmpty then .tested else .refuted
    source := s!"{l.tool} report", scope := some s!"{l.tool} {version}"
    trace := hits.map fun h => s!"line {h.line}: {h.rule}: {h.message}" ++
      ((facet.safer.map fun s => s!" (safer: {s})").getD "") }

/-- Files the claims cover: those the linter checked, then any a finding
names that the list left out. -/
def files (checked : List String) (findings : List Finding) : List String :=
  (checked ++ findings.map (·.file)).eraseDups

/-- Claims from a linter's findings, a section per facet it covers. Findings
whose rule the mapping doesn't know go back as `unmapped`. -/
def Linter.claims (fs : StoreFacets) (l : Linter) (version : String) (checked : List String)
    (findings : List Finding) : List Section × List Finding :=
  let fls := files checked findings
  ((l.covers fs).map fun f => { name := f.id, claims := fls.map (l.claimFor version findings f) },
   findings.filter fun f => (l.facetsOf f.rule).isEmpty)

theorem claimFor_refuted_iff (l : Linter) (v : String) (fds : List Finding) (f : Facet) (file : String) :
    (l.claimFor v fds f file).level = .refuted ↔ (l.hits fds f.id file).isEmpty = false := by
  unfold Linter.claimFor
  cases h : (l.hits fds f.id file).isEmpty <;> simp [h]

theorem claimFor_tested_iff (l : Linter) (v : String) (fds : List Finding) (f : Facet) (file : String) :
    (l.claimFor v fds f file).level = .tested ↔ (l.hits fds f.id file).isEmpty = true := by
  unfold Linter.claimFor
  cases h : (l.hits fds f.id file).isEmpty <;> simp [h]

/-! ## Issues -/

/-- `TR0811`: a rule or linter mapping names a facet the file doesn't define.
`TR0812`: two rules or two linter rules share an id. -/
def issues (fs : StoreFacets) : List String :=
  let known := fs.facets.map (·.id)
  let ruleFacets := fs.rules.flatMap fun r => (r.values.map (·.facet)).filter (!known.contains ·) |>.map
    fun f => s!"TR0811 rule {r.id} names facet {f}, which isn't defined"
  let linterFacets := fs.linters.flatMap fun l => l.rules.flatMap fun r => (r.facets.filter (!known.contains ·)).map
    fun f => s!"TR0811 {l.tool} rule {r.rule} names facet {f}, which isn't defined"
  let dup (what : String) (ids : List String) :=
    (ids.filter fun i => ids.count i > 1).eraseDups.map fun i => s!"TR0812 {what} {i} appears twice"
  ruleFacets ++ linterFacets ++ dup "rule" (fs.rules.map (·.id)) ++
    fs.linters.flatMap fun l => dup s!"{l.tool} rule" (l.rules.map (·.rule))

/-! ## JSON -/

partial def dropNulls : Json → Json
  | .obj kvs => Json.mkObj (kvs.foldl (fun acc k v => if v.isNull then acc else acc ++ [(k, dropNulls v)]) [])
  | .arr xs => .arr (xs.map dropNulls)
  | j => j

def toJson (fs : StoreFacets) : Json :=
  dropNulls (Json.mergeObj (Json.mkObj [("format", Json.str format)]) (Lean.toJson fs))

def fromJson? (j : Json) : Except String StoreFacets := do
  let f ← j.getObjValAs? String "format"
  if f != format then throw s!"expected {format}, got {f}"
  Lean.fromJson? j

def Finding.toJson (f : Finding) : Json :=
  Json.mkObj [("file", Json.str f.file), ("line", Lean.toJson f.line), ("rule", Json.str f.rule),
    ("message", Json.str f.message)]

end StoreFacets
end Tribrach
