import Tribrach.StorePlanGen
import Tribrach.TableSuite

/-!
Writes and checks `tests/conformance/store-dialect.json`: how
`Tribrach.StoreDialect.render` spells neutral tables with neutral dialects,
and how `StoreDialect.refusal` reads a store's reports back.

From the repository root:

* `lake env lean --run tools/StoreDialectCases.lean` checks the committed file;
* `lake env lean --run tools/StoreDialectCases.lean write` rewrites it.

The dialects here are made up for the cases ("Example SQL"); real stores'
dialects live in `tribrach-data`.
-/

open Lean Tribrach Schema Table StoreDialect

def path : System.FilePath := "tests/conformance/store-dialect.json"

/-! ## Neutral tables -/

def itemTy : Ty := .obj [
  req "id" (.str (pat := some .slug)),
  req "name" (.str (some 1) (some 40)),
  req "qty" (.int (some 0) (some 1000) (some 5)),
  req "kind" (.enum ["tool", "part"]),
  req "version" (.constInt 2),
  opt "code" (.str (pat := some (.hex 16))),
  opt "added" (.str (pat := some .instant)),
  opt "meta" (.obj [req "source" (.enum ["app", "kiosk"])]),
  req "active" .bool]

def orderTy : Ty := .obj [
  req "id" (.int (some 1)),
  req "item" (.str (pat := some .slug)),
  req "slot" (.int (some 1) (some 9))]

def noteTy : Ty := .obj [
  req "id" (.int (some 1)),
  opt "item" (.str (pat := some .slug)),
  req "text" (.str (some 1) (some 200))]

def logTy : Ty := .obj [
  req "id" (.int (some 1)),
  req "order" (.int (some 1)),
  req "line" (.str (maxLen := some 80))]

def build : Except String (List Table) := do
  return [
    ← Table.ofTy "items" itemTy ["id"],
    ← Table.ofTy "orders" orderTy ["id"] (unique := [["item", "slot"]])
      (foreignKeys := [{ cols := ["item"], table := "items", refCols := ["id"], onDelete := .restrict }]),
    ← Table.ofTy "notes" noteTy ["id"]
      (foreignKeys := [{ cols := ["item"], table := "items", refCols := ["id"], onDelete := .setNull }]),
    ← Table.ofTy "logs" logTy ["id"]
      (foreignKeys := [{ cols := ["order"], table := "orders", refCols := ["id"], onDelete := .cascade }])]

def tables : List Table := match build with | .ok ts => ts | .error _ => []

#guard tables.length == 4

/-! ## Neutral dialects -/

def errors : List ErrorMap := [
  { code := "23514", reason := "check", kind := some "check" },
  { code := "23502", reason := "check", kind := some "notNull" },
  { code := "23505", reason := "primary-key" },
  { code := "23505", reason := "unique" },
  { code := "23503", on := "insert", reason := "foreign-key" },
  { code := "23503", on := "delete", reason := "restrict" },
  { code := "X0001", reason := "unknown-table", lookup := false },
  { code := "X0002", reason := "unknown-column", lookup := false }]

/-- Enforces every check kind it can, and every delete rule. -/
def full : StoreDialect := {
  store := "example", id := "example.full.v1", servers := ">=1 <3"
  ident := ⟨"\"", "\"", "\"\""⟩, literal := ⟨"'", "'", "''"⟩
  types := { bool := "BOOLEAN", int := "BIGINT", text := "TEXT", instant := "BIGINT", json := "JSON" }
  templates := {
    createTable := "CREATE TABLE {table} ({items})", itemSep := ", "
    column := "{column} {type}{notNull}", notNull := " NOT NULL"
    primaryKey := "CONSTRAINT {name} PRIMARY KEY ({columns})"
    unique := "CONSTRAINT {name} UNIQUE ({columns})"
    foreignKey := "CONSTRAINT {name} FOREIGN KEY ({columns}) REFERENCES {refTable} ({refColumns}) ON DELETE {onDelete}"
    check := "CONSTRAINT {name} CHECK ({expr})"
    insert := "INSERT INTO {table} ({columns}) VALUES ({values})", delete := "DELETE FROM {table} WHERE {key}"
    select := "SELECT {columns} FROM {table} ORDER BY {order}", param := "${n}", keyEq := "{column} = {param}"
    orderBy := "{column}", orderText := "{column} COLLATE BINARY"
    listSep := ", ", conj := " AND ", boolFalse := "FALSE", boolTrue := "TRUE" }
  onDelete := { restrict := "RESTRICT", cascade := some "CASCADE", setNull := some "SET NULL" }
  naming := {
    check := "{table}_c{n}", primaryKey := "{table}_pkey", unique := "{table}_u{n}"
    foreignKey := "{table}_f{n}", notNull := "{table}.{column}", maxLength := some 63 }
  checks := {
    range := some ⟨"{column} >= {min}", "{column} <= {max}"⟩
    length := some ⟨"LENGTH({column}) >= {min}", "LENGTH({column}) <= {max}"⟩
    multipleOf := some "MOD({column}, {n}) = 0"
    pattern := some ⟨["slug", "hex16"], "{column} MATCHES {regex}"⟩
    oneOf := some "{column} IN ({values})"
    equals := some "{column} = {value}" }
  errors := errors
  probes := {
    locks := "SELECT mode FROM example_locks WHERE session = $1"
    rewrite := "SELECT generation FROM example_files WHERE name = $1"
    invalidIndexes := "SELECT name FROM example_indexes WHERE valid = FALSE" } }

/-- A store with few checks and no `SET NULL`: most checks go to the app. -/
def plain : StoreDialect := { full with
  id := "example.plain.v1"
  ident := ⟨"`", "`", "``"⟩
  types := { bool := "INT", int := "INT", text := "VARCHAR", instant := "INT", json := "TEXT" }
  templates := { full.templates with column := "{column} {type}{notNull}", boolFalse := "0", boolTrue := "1" }
  onDelete := { restrict := "NO ACTION", cascade := some "CASCADE" }
  naming := { full.naming with check := "ck_{table}_{n}", maxLength := some 16 }
  checks := { range := some ⟨"{column} >= {min}", "{column} <= {max}"⟩, oneOf := some "{column} IN ({values})" } }

/-- A dialect whose templates name a placeholder they are never given. -/
def broken : StoreDialect := { full with
  id := "example.broken.v1"
  templates := { full.templates with check := "CONSTRAINT {name} CHECK ({expression})" } }

#guard full.issues.isEmpty && plain.issues.isEmpty
#guard broken.issues.length == 1

/-! ## Cases -/

def renderCases : List (String × String × StoreDialect × List Table) := [
  ("full", "every check the dialect knows goes to the store; JSON shapes stay with the app", full, tables),
  ("plain", "only range and oneOf go to the store; the rest are the app's", plain,
    tables.filter (·.name != "notes")),
  ("no-set-null", "a table needs a delete rule the store doesn't have: refused", plain, tables),
  ("name-too-long", "a constraint name longer than the store allows: refused",
    { plain with naming := { plain.naming with check := "{table}_check_constraint_{n}" } }, tables.take 1)]

def renderJson : Except String Rendered → Json
  | .ok r => r.toJson
  | .error e => Json.mkObj [("error", Json.str e)]

def rendered : Rendered := match full.render tables with | .ok r => r | .error _ => ⟨[], [], []⟩

def refusalCases : List (String × String × String × String × String) := [
  ("check", "a check constraint", "insert", "23514", "items_c4"),
  ("check-code-for-not-null", "the check code naming a not-null failure: no refusal, since the code is for checks", "insert", "23514", "items.name"),
  ("not-null", "a not-null failure, named by column", "insert", "23502", "items.name"),
  ("primary-key", "the primary key", "insert", "23505", "orders_pkey"),
  ("unique", "a unique key", "insert", "23505", "orders_u1"),
  ("foreign-key", "a foreign key on insert", "insert", "23503", "orders_f1"),
  ("restrict", "the same foreign key on delete: restrict", "delete", "23503", "orders_f1"),
  ("cascade-key-on-delete", "a cascading key never refuses a delete: no refusal", "delete", "23503", "logs_f1"),
  ("unknown-table", "an unknown table, named by the store", "insert", "X0001", "widgets"),
  ("unknown-code", "a code the dialect doesn't map: no refusal", "insert", "99999", "items_c1"),
  ("unknown-name", "a name nothing rendered: no refusal", "insert", "23514", "items_c99")]

def refusalJson : Option Refusal → Json
  | some r => StoreDialect.refusalJson r
  | none => .null

/-! ## A plan from the table suite -/

def suitePlan : Except String StorePlan.Plan :=
  full.planOf TableSuite.tables (TableSuite.cases.map fun c => (c.id, c.about, c.steps))
    { section_ := "Store", subject := "example tables", statement := "the store keeps the table rules as core does" }
    (source := some "tests/conformance/tables.json")

#guard suitePlan.toBool

-- A primary key refusal names only its columns, so the constraint is looked
-- for in the step's table: a duplicate in the second of two tables keyed
-- by `id` is that table's key.
def twoKeyed : List Table := [
  { name := "a", columns := [{ name := "id", kind := .int, nullable := false, wire := .int }], primaryKey := ["id"], checks := [] },
  { name := "b", columns := [{ name := "id", kind := .int, nullable := false, wire := .int }], primaryKey := ["id"], checks := [] }]

#guard (full.planOf twoKeyed [("dup", "", [.insert "b" [("id", .int 1)], .insert "b" [("id", .int 1)]])]
    { section_ := "", subject := "", statement := "" }).toOption.map (fun p => p.cases.map fun c =>
      c.steps.map fun s => match s.expect with | .refused _ _ k => k | _ => none) ==
  some [[none, some "b_pkey"]]
#guard (suitePlan.toOption.map (·.cases.length)) == some TableSuite.cases.length

def file : Json := Json.mkObj [
  ("format", Json.str "tribrach.conformance.store-dialect.v1"),
  ("about", Json.str "Store dialects (tribrach.store-dialect.v1) and the reference renderer (Tribrach.StoreDialect). Templates are filled in one pass: {key} becomes its value, values are not scanned again, and an unknown {key} stays as written. Names and string literals are quoted as start + text with every stop replaced by escape + stop. Per table, in order: checks split by Table.split with the dialect's capabilities (not-null, keys, and each check kind the dialect gives; a pattern by name; cascade and setNull when the delete rule is given); columns (notNull filled when the table's not-null check goes to the store), then the primary key, unique keys, foreign keys and the store's other checks, numbered from 1 per kind, joined by itemSep into createTable. Range and length bounds that are present are joined by conj. Names: each not-null check, then primary key, unique keys, foreign keys (foreign-key detail '<cols>-><table>', plus restrict detail '<table>.<cols>-><table>' when the rule is restrict) and checks (detail the check id). app lists the ids of checks left to the app. A refusal is read from the first error whose code matches and whose on is the operation or any; with lookup, the detail is the named constraint's refusal for that reason, and there is none if the name or reason is unknown; without lookup, the detail is the name. Written by tools/StoreDialectCases.lean."),
  ("tables", Json.arr (tables.map Table.toJson).toArray),
  ("dialects", Json.arr ([full, plain, broken].map StoreDialect.toJson).toArray),
  ("issues", Json.arr ([full, plain, broken].map fun d => Json.mkObj [("dialect", Json.str d.id),
    ("issues", Json.arr (d.issues.map Json.str).toArray)]).toArray),
  ("render", Json.arr (renderCases.map fun (cid, about, d, ts) => Json.mkObj [("id", Json.str cid),
    ("about", Json.str about), ("dialect", d.toJson), ("tables", Json.arr (ts.map (Json.str ·.name)).toArray),
    ("expect", renderJson (d.render ts))]).toArray),
  ("refusals", Json.mkObj [("dialect", Json.str full.id), ("render", Json.str "full"),
    ("cases", Json.arr (refusalCases.map fun (cid, about, op, code, name) => Json.mkObj [("id", Json.str cid),
      ("about", Json.str about), ("op", Json.str op), ("code", Json.str code), ("name", Json.str name),
      ("expect", refusalJson (full.refusal rendered op code name))]).toArray)]),
  ("plan", Json.mkObj [("about", Json.str "tools/StoreDialectCases.lean runs StoreDialect.planOf with the full dialect on the table suite (Tribrach.TableSuite, the cases in tables.json): a step core accepts is ok; the step core refuses is refused with the code and constraint the dialect reports for it, ending the case; a step refused by a check the app enforces is ok in the store, ending the case; a case core finishes ends with a query per table giving core's rows, every column, sorted by primary key."),
    ("plan", match suitePlan with | .ok p => p.toJson | .error e => Json.mkObj [("error", Json.str e)])])]

-- The renderer refuses what it must and reads refusals back.
#guard (renderCases.map fun (_, _, d, ts) => (d.render ts).toBool) == [true, true, false, false]
#guard (refusalCases.map fun (_, _, op, code, name) => (full.refusal rendered op code name).map (·.reason)) ==
  [some "check", none, some "check", some "primary-key", some "unique", some "foreign-key", some "restrict", none,
   some "unknown-table", none, none]
-- Dialects read back.
#guard [full, plain, broken].all fun d => (StoreDialect.fromJson? d.toJson).toOption == some d

def main (args : List String) : IO UInt32 := do
  let text := file.pretty ++ "\n"
  if args == ["write"] then
    IO.FS.writeFile path text
    IO.println s!"wrote {path}: {renderCases.length} render cases, {refusalCases.length} refusal cases"
    return 0
  if (← IO.FS.readFile path) == text then
    IO.println s!"ok   {path}: matches Tribrach.StoreDialect"
    return 0
  IO.eprintln s!"{path} is out of date; run `lake env lean --run tools/StoreDialectCases.lean write`"
  return 1
