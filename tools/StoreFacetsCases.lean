import Tribrach.StoreFacets

/-!
Writes and checks `tests/conformance/store-facets.json`: how the catalog
classifies statements and how a linter's report becomes findings and
evidence claims, as `Tribrach.StoreFacets` does it.

From the repository root:

* `lake env lean --run tools/StoreFacetsCases.lean` checks the committed file;
* `lake env lean --run tools/StoreFacetsCases.lean write` rewrites it.

The store and linters here are made up for the cases; real stores' facets
and real tools' mappings live in `tribrach-data`.
-/

open Lean (Json) 
open Tribrach Evidence StoreFacets

def path : System.FilePath := "tests/conformance/store-facets.json"

def catalog : StoreFacets := {
  facets := [
    { id := "rewrite", statement := "no statement rewrites a whole table" },
    { id := "lock", statement := "no statement holds a lock that blocks writes for longer than a catalog change" },
    { id := "validation", statement := "new constraints don't scan existing rows while holding a write lock"
      safer := some "add the constraint as not yet valid, then validate it" },
    { id := "online-index", statement := "indexes build without blocking writes"
      safer := some "build the index online" }]
  rules := [
    { id := "add-required-column", store := "example", before := some 3
      keywords := ["ALTER TABLE", "ADD COLUMN", "NOT NULL"]
      values := [⟨"rewrite", "yes"⟩, ⟨"lock", "exclusive"⟩] },
    { id := "add-required-column-default", store := "example", since := some 3
      keywords := ["ALTER TABLE", "ADD COLUMN", "NOT NULL", "DEFAULT"]
      values := [⟨"rewrite", "no"⟩, ⟨"lock", "exclusive-brief"⟩] },
    { id := "create-index", store := "example", keywords := ["CREATE", "INDEX"], excluding := ["ONLINE"]
      values := [⟨"online-index", "no"⟩, ⟨"lock", "share"⟩] },
    { id := "create-index-online", store := "example", keywords := ["CREATE", "INDEX", "ONLINE"]
      values := [⟨"online-index", "yes"⟩] },
    { id := "add-check", store := "example", keywords := ["ADD", "CHECK"], excluding := ["NOT VALID"]
      values := [⟨"validation", "in-place"⟩] }]
  linters := [
    { tool := "examplelint", versions := ">=1 <2", store := "example"
      report := { findings := "results", file := "path", line := "location.line", rule := "check", message := "text" }
      rules := [⟨"blocking-index", ["online-index", "lock"]⟩, ⟨"required-column", ["rewrite", "lock"]⟩,
        ⟨"validate-later", ["validation"]⟩] },
    { tool := "flatlint", versions := "2.x", store := "example"
      report := { file := "file", line := "line", rule := "rule_id", message := "msg" }
      rules := [⟨"FL01", ["rewrite"]⟩] }] }

#guard catalog.issues.isEmpty

def broken : StoreFacets := { catalog with
  rules := catalog.rules ++ [{ id := "create-index", store := "example", keywords := ["X"], values := [⟨"speed", "fast"⟩] }] }

#guard broken.issues == ["TR0811 rule create-index names facet speed, which isn't defined",
  "TR0812 rule create-index appears twice"]

def classifyCases : List (String × Nat × String) := [
  ("ALTER TABLE items ADD COLUMN size int NOT NULL", 2),
  ("alter table items\n  add column size int not null default 0", 3),
  ("ALTER TABLE items ADD COLUMN size int", 3),
  ("CREATE INDEX items_kind ON items (kind)", 3),
  ("CREATE INDEX ONLINE items_kind ON items (kind)", 3),
  ("ALTER TABLE items ADD CONSTRAINT qty CHECK (qty >= 0)", 3),
  ("ALTER TABLE items ADD CONSTRAINT qty CHECK (qty >= 0) NOT VALID", 3)].map fun (s, v) => (s, v, "example")

def obj (kvs : List (String × Json)) : Json := Json.mkObj kvs

def exFinding (file : String) (line : Nat) (rule text : String) : Json :=
  obj [("path", file), ("location", obj [("line", Lean.toJson line), ("column", Lean.toJson 1)]), ("check", rule),
    ("text", text), ("severity", "warning")]

def importCases : List (String × String × String × String × List String × Json) := [
  ("clean", "no findings: every covered facet is tested for every file", "examplelint", "1.4.0",
    ["migrations/001.sql", "migrations/002.sql"], obj [("results", Json.arr #[])]),
  ("findings", "findings refute the facets their rules are about, in the file they are in", "examplelint", "1.4.0",
    ["migrations/001.sql", "migrations/002.sql"], obj [("results", Json.arr #[
      exFinding "migrations/002.sql" 3 "blocking-index" "index built without ONLINE",
      exFinding "migrations/002.sql" 7 "required-column" "required column without a default",
      exFinding "migrations/001.sql" 12 "validate-later" "check validated in place"])]),
  ("unlisted-file", "a finding in a file the list left out adds that file", "examplelint", "1.4.0",
    ["migrations/001.sql"], obj [("results", Json.arr #[exFinding "migrations/003.sql" 1 "required-column" "required column"])]),
  ("unmapped", "a rule the mapping doesn't know comes back unmapped and makes no claim", "examplelint", "1.4.0",
    ["migrations/001.sql"], obj [("results", Json.arr #[exFinding "migrations/001.sql" 2 "trailing-space" "trailing space"])]),
  ("flat", "a report that is the array itself", "flatlint", "2.1",
    ["a.sql"], Json.arr #[obj [("file", "a.sql"), ("line", Lean.toJson 4), ("rule_id", "FL01"), ("msg", "rewrites table")]]),
  ("bad-report", "a finding without a line: the report can't be read", "examplelint", "1.4.0",
    ["migrations/001.sql"], obj [("results", Json.arr #[obj [("path", "migrations/001.sql"), ("check", "blocking-index"), ("text", "x")]])])]

def linterNamed (tool : String) : StoreFacets.Linter :=
  (catalog.linters.find? (·.tool == tool)).getD { tool, versions := "", store := "", report := { file := "", line := "", rule := "", message := "" }, rules := [] }

def importJson (tool version : String) (files : List String) (report : Json) : Json :=
  let l := linterNamed tool
  match l.read report with
  | .error e => obj [("error", Json.str e)]
  | .ok fds =>
    let (sections, unmapped) := l.claims catalog version files fds
    obj [("findings", Json.arr (fds.map Finding.toJson).toArray),
      ("report", Report.toJson { title := s!"{tool} {version}", sections }),
      ("unmapped", Json.arr (unmapped.map Finding.toJson).toArray)]

def file : Json := obj [
  ("format", "tribrach.conformance.store-facets.v1"),
  ("about", Json.str "Store facets (tribrach.store-facets.v1): what the catalog says about a statement and how a linter's report becomes evidence. A rule matches a statement for its store when the server major is in [since, before), its keywords appear in order and none of excluding appears, comparing upper case with runs of whitespace as one space; classify lists every matching rule in order with its values. Reading a report: findings is the dotted path to the array (empty: the report itself), file, line, rule and message dotted paths inside each finding; a missing or mistyped field is an error. Claims: one section per facet the linter's rules name, in the facets file's order; in each, one claim per file (the files given, then any a finding names, without repeats), subject the file, statement the facet's, source '<tool> report', scope '<tool> <version>'; refuted with trace 'line <n>: <rule>: <message>' (plus ' (safer: <safer>)' when the facet has one) for each finding in that file whose rule names the facet, else tested. Findings whose rule the mapping doesn't name are returned as unmapped. Written by tools/StoreFacetsCases.lean."),
  ("facets", catalog.toJson),
  ("issues", obj [("facets", broken.toJson), ("expect", Json.arr (broken.issues.map Json.str).toArray)]),
  ("classify", Json.arr (classifyCases.map fun (stmt, major, store) => obj [("statement", Json.str stmt),
    ("store", Json.str store), ("major", Lean.toJson major),
    ("expect", Json.arr ((catalog.classify store major stmt).map fun (id, vs) =>
      obj [("rule", Json.str id), ("values", Lean.toJson vs)]).toArray)]).toArray),
  ("imports", Json.arr (importCases.map fun (cid, about, tool, version, files, report) => obj [
    ("id", Json.str cid), ("about", Json.str about), ("tool", Json.str tool), ("version", Json.str version),
    ("files", Json.arr (files.map Json.str).toArray), ("report", report),
    ("expect", importJson tool version files report)]).toArray)]

-- The catalog and the reader do what the cases say.
#guard classifyCases.map (fun (s, v, st) => (catalog.classify st v s).map (·.1)) ==
  [["add-required-column"], ["add-required-column-default"], [], ["create-index"], ["create-index-online"],
   ["add-check"], []]
#guard importCases.map (fun (_, _, tool, v, fs, r) => match (linterNamed tool).read r with
    | .ok fds => (((linterNamed tool).claims catalog v fs fds).1.flatMap (·.claims)).map (·.level.name)
    | .error _ => ["error"]) ==
  [["tested", "tested", "tested", "tested", "tested", "tested", "tested", "tested"],
   ["tested", "refuted", "tested", "refuted", "refuted", "tested", "tested", "refuted"],
   ["tested", "refuted", "tested", "refuted", "tested", "tested", "tested", "tested"],
   ["tested", "tested", "tested", "tested"],
   ["refuted"],
   ["error"]]
-- Facets files read back.
#guard (StoreFacets.fromJson? catalog.toJson).toOption == some catalog

def main (args : List String) : IO UInt32 := do
  let text := file.pretty ++ "\n"
  if args == ["write"] then
    IO.FS.writeFile path text
    IO.println s!"wrote {path}: {classifyCases.length} classify cases, {importCases.length} import cases"
    return 0
  if (← IO.FS.readFile path) == text then
    IO.println s!"ok   {path}: matches Tribrach.StoreFacets"
    return 0
  IO.eprintln s!"{path} is out of date; run `lake env lean --run tools/StoreFacetsCases.lean write`"
  return 1
