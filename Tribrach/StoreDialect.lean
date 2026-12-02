import Tribrach.Table

/-!
# Store dialects

A dialect (`tribrach.store-dialect.v1`) says how one store spells core's
tables and how it reports refusals, as data: column types, statement
templates with named placeholders, quoting, constraint naming, which checks
the store enforces and with what expression, error codes mapped to core's
refusal reasons, and the query text for run-plan probes.

`render` is the reference renderer: tables plus a dialect give the setup
SQL, the constraint names a store will report, and the checks left to the
app's decoders. Instruments and data packs render alike because the
conformance cases in `tests/conformance/store-dialect.json` are written from
it. Core holds the format and the renderer, never a real store's dialect;
those live in `tribrach-data`.

Templates are filled in one pass: `{key}` is replaced by the key's value and
values are never scanned again, so a value may hold braces. A `{key}` the
template has no value for stays as written; `Dialect.issues` reports it
(`TR0801`).
-/

namespace Tribrach
namespace StoreDialect

open Lean Table

/-- How a name or a string literal is quoted: `start`, the text with every
`stop` replaced by `escape`, then `stop`. -/
structure Quote where
  start : String
  stop : String
  escape : String
  deriving ToJson, FromJson, Repr, BEq

/-- The store's column type for each core column kind. An instant is
integer seconds in UTC; a JSON column holds nested values. -/
structure Types where
  bool : String
  int : String
  text : String
  instant : String
  json : String
  deriving ToJson, FromJson, Repr, BEq

/-- Statement templates. Placeholders:

* `createTable`: `{table}`, `{items}` (the items joined by `itemSep`);
* `column`: `{column}`, `{type}`, `{notNull}` (`notNull` or empty);
* `primaryKey`, `unique`: `{name}`, `{columns}`;
* `foreignKey`: `{name}`, `{columns}`, `{refTable}`, `{refColumns}`,
  `{onDelete}`;
* `check`: `{name}`, `{expr}`;
* `insert`: `{table}`, `{columns}`, `{values}` (parameters);
* `delete`: `{table}`, `{key}` (`keyEq` for each key column, joined by
  `conj`);
* `select`: `{table}`, `{columns}`, `{order}` (`orderBy`, or `orderText` for
  a text column, for each primary key column, joined by `listSep`);
* `param`: `{n}`, the parameter's number from 1; `keyEq`: `{column}`,
  `{param}`; `orderBy`, `orderText`: `{column}`. Text keys sort by code
  point, so `orderText` asks the store for that order.

Column lists are joined by `listSep`, parts of one check by `conj`. -/
structure Templates where
  createTable : String
  itemSep : String
  column : String
  notNull : String
  primaryKey : String
  unique : String
  foreignKey : String
  check : String
  insert : String
  delete : String
  select : String
  param : String
  keyEq : String
  orderBy : String
  orderText : String
  listSep : String
  conj : String
  boolFalse : String
  boolTrue : String
  deriving ToJson, FromJson, Repr, BEq

/-- What follows a foreign key for each delete rule. A rule left out is
one the store can't enforce, and `render` refuses tables that need it. -/
structure OnDeleteSql where
  restrict : String
  cascade : Option String := none
  setNull : Option String := none
  deriving ToJson, FromJson, Repr, BEq

/-- Constraint names, with `{table}` and `{n}` (counted from 1 per table and
kind, in core's order). `notNull` takes `{table}` and `{column}`: it is how
the store identifies a not-null failure, which is often by column. -/
structure Naming where
  primaryKey : String
  unique : String
  foreignKey : String
  check : String
  notNull : String
  /-- The longest constraint name the store keeps, in bytes (not-null
  names are the store's, not created, so they aren't limited). -/
  maxLength : Option Nat := none
  deriving ToJson, FromJson, Repr, BEq

/-- Both bounds of a range or length check, each with `{column}` and
`{min}` or `{max}`. -/
structure Bounds where
  min : String
  max : String
  deriving ToJson, FromJson, Repr, BEq

/-- Patterns the store enforces, by core pattern name, with `{column}` and
`{regex}` (core's regex as a string literal). Listing a name is the
dialect's claim that the store's regex engine matches core's regex. -/
structure PatternSql where
  names : List String
  expr : String
  deriving ToJson, FromJson, Repr, BEq

/-- The check expressions the store enforces natively. A kind left out is
enforced by the app's decoders (`Table.split`). Not-null is the column's
`notNull`; JSON shapes are always the app's. Placeholders: `{column}`, and
`{n}` for `multipleOf`, `{values}` for `oneOf`, `{value}` for `equals`. -/
structure CheckSql where
  range : Option Bounds := none
  length : Option Bounds := none
  multipleOf : Option String := none
  pattern : Option PatternSql := none
  oneOf : Option String := none
  equals : Option String := none
  deriving ToJson, FromJson, Repr, BEq

/-- A code the store reports, and the core refusal reason it means for an
operation (`insert`, `delete`, `any`). With `lookup`, the store also names
the constraint and the detail comes from the rendered names; without it,
the detail is the name the store gave (an unknown table or column). `kind`,
when given, is the kind of constraint the code is for (`notNull`,
`primaryKey`, `unique`, `foreignKey`, `check`), for stores that report a
not-null failure and a check failure with different codes. -/
structure ErrorMap where
  code : String
  on : String := "any"
  reason : String
  lookup : Bool := true
  kind : Option String := none
  deriving ToJson, FromJson, Repr, BEq

/-- Query text for each run-plan probe. -/
structure Probes where
  locks : String
  rewrite : String
  invalidIndexes : String
  deriving ToJson, FromJson, Repr, BEq

end StoreDialect

open Lean StoreDialect in
structure StoreDialect where
  store : String
  id : String
  servers : String
  ident : Quote
  literal : Quote
  types : Types
  templates : Templates
  onDelete : OnDeleteSql
  naming : Naming
  checks : CheckSql
  errors : List ErrorMap
  probes : Probes
  deriving ToJson, FromJson, Repr, BEq

namespace StoreDialect

open Lean Table

def format : String := "tribrach.store-dialect.v1"

/-- Fill a template in one pass. -/
def fill (tmpl : String) (vals : List (String × String)) : String :=
  match tmpl.splitOn "{" with
  | [] => ""
  | first :: rest => first ++ String.join (rest.map fun part =>
      match part.splitOn "}" with
      | key :: tail@(_ :: _) =>
        match vals.lookup key with
        | some v => v ++ "}".intercalate tail
        | none => "{" ++ part
      | _ => "{" ++ part)

/-- The placeholders a template names. -/
def placeholders (tmpl : String) : List String :=
  (tmpl.splitOn "{").drop 1 |>.filterMap fun part =>
    match part.splitOn "}" with
    | key :: _ :: _ => some key
    | _ => none

def Quote.apply (q : Quote) (s : String) : String := q.start ++ s.replace q.stop q.escape ++ q.stop

/-- The capabilities a dialect gives a store, for a table: patterns are
matched by name against the table's pattern checks. -/
def caps (d : StoreDialect) (t : Table) : List Capability :=
  [.notNull, .primaryKey, .unique, .foreignKey] ++
  (if d.checks.range.isSome then [.range] else []) ++
  (if d.checks.length.isSome then [.length] else []) ++
  (if d.checks.multipleOf.isSome then [.multipleOf] else []) ++
  (if d.checks.oneOf.isSome then [.oneOf] else []) ++
  (if d.checks.equals.isSome then [.equals] else []) ++
  (if d.onDelete.cascade.isSome then [.cascade] else []) ++
  (if d.onDelete.setNull.isSome then [.setNull] else []) ++
  (t.checks.filterMap fun
    | .pattern _ p => if ((d.checks.pattern.map (·.names)).getD []).contains p.name then some (.pattern p) else none
    | _ => none)

/-- The checks the store enforces and the ones left to the app. -/
def plan (d : StoreDialect) (t : Table) : List Check × List Check := split (d.caps t) t.checks

/-- Together the store's checks and the app's accept exactly the rows the
table accepts, whatever the dialect enforces. -/
theorem plan_iff (d : StoreDialect) (t : Table) (r : Row) :
    ((d.plan t).1.all (·.holds r) && (d.plan t).2.all (·.holds r)) = t.checks.all (·.holds r) :=
  split_iff (d.caps t) t.checks r

/-- A constraint a store will name, and the refusals it stands for. -/
structure Named where
  name : String
  table : String
  refusals : List Refusal
  /-- `notNull`, `primaryKey`, `unique`, `foreignKey` or `check`. -/
  kind : String
  deriving Repr, BEq

/-- What `render` gives: one statement per table, the names, and the ids of
checks the app's decoders enforce. -/
structure Rendered where
  setup : List String
  names : List Named
  app : List String
  deriving Repr, BEq

def literalOf (d : StoreDialect) : Value → Except String String
  | .int i => pure (toString i)
  | .text s => pure (d.literal.apply s)
  | .bool b => pure (if b then d.templates.boolTrue else d.templates.boolFalse)
  | v => throw s!"no literal for {Table.Value.toJson v |>.compress}"

def bounds (d : StoreDialect) (b : Bounds) (col : String) (lo hi : Option String) : Except String String :=
  match (lo.map fun v => fill b.min [("column", col), ("min", v)]).toList ++
      (hi.map fun v => fill b.max [("column", col), ("max", v)]).toList with
  | [] => throw s!"check on {col} bounds nothing"
  | parts => pure (d.templates.conj.intercalate parts)

def need (what : String) : Option α → Except String α
  | some a => pure a
  | none => throw s!"dialect has no {what}"

/-- The expression for a check the store enforces. -/
def checkExpr (d : StoreDialect) (c : Check) : Except String String :=
  let col := d.ident.apply c.col
  match c with
  | .range _ lo hi => do
    bounds d (← need "range" d.checks.range) col (lo.map toString) (hi.map toString)
  | .length _ lo hi => do
    bounds d (← need "length" d.checks.length) col (lo.map toString) (hi.map toString)
  | .multipleOf _ n => do
    let t ← need "multipleOf" d.checks.multipleOf
    pure (fill t [("column", col), ("n", toString n)])
  | .pattern _ p => do
    let t ← need "pattern" d.checks.pattern
    pure (fill t.expr [("column", col), ("regex", d.literal.apply p.regex)])
  | .oneOf _ vs => do
    let t ← need "oneOf" d.checks.oneOf
    pure (fill t [("column", col), ("values", d.templates.listSep.intercalate (vs.map d.literal.apply))])
  | .equals _ v => do
    let t ← need "equals" d.checks.equals
    let l ← d.literalOf v
    pure (fill t [("column", col), ("value", l)])
  | .notNull _ => throw "not-null is a column attribute"
  | .shape .. => throw "shapes are the app's"

def typeOf (d : StoreDialect) : Kind → String
  | .bool => d.types.bool | .int => d.types.int | .text => d.types.text
  | .instant => d.types.instant | .json => d.types.json

def nameOf (d : StoreDialect) (tmpl : String) (vals : List (String × String)) : Except String String := do
  let n := fill tmpl vals
  if let some m := d.naming.maxLength then
    if n.utf8ByteSize > m then throw s!"name {n} is longer than {m} bytes"
  return n

def onDeleteOf (d : StoreDialect) : OnDelete → Except String String
  | .restrict => pure d.onDelete.restrict
  | .cascade => need "cascade delete rule" d.onDelete.cascade
  | .setNull => need "setNull delete rule" d.onDelete.setNull

/-- Render one table. -/
def renderTable (d : StoreDialect) (t : Table) : Except String (String × List Named × List String) := do
  let (store, app) := d.plan t
  let q := d.ident.apply
  let cols (cs : List String) := d.templates.listSep.intercalate (cs.map q)
  let tmpl := d.templates
  let notNull := store.filterMap fun | .notNull c => some c | _ => none
  let columns := t.columns.map fun c => fill tmpl.column
    [("column", q c.name), ("type", d.typeOf c.kind), ("notNull", if notNull.contains c.name then tmpl.notNull else "")]
  let mut items := columns
  let mut names : List Named := []
  for c in notNull do
    names := names ++ [⟨fill d.naming.notNull [("table", t.name), ("column", c)], t.name,
      [⟨"check", Check.id t.name (.notNull c)⟩], "notNull"⟩]
  if !t.primaryKey.isEmpty then
    let n ← d.nameOf d.naming.primaryKey [("table", t.name)]
    items := items ++ [fill tmpl.primaryKey [("name", q n), ("columns", cols t.primaryKey)]]
    names := names ++ [⟨n, t.name, [⟨"primary-key", ",".intercalate t.primaryKey⟩], "primaryKey"⟩]
  for (u, i) in t.unique.zipIdx 1 do
    let n ← d.nameOf d.naming.unique [("table", t.name), ("n", toString i)]
    items := items ++ [fill tmpl.unique [("name", q n), ("columns", cols u)]]
    names := names ++ [⟨n, t.name, [⟨"unique", ",".intercalate u⟩], "unique"⟩]
  for (fk, i) in t.foreignKeys.zipIdx 1 do
    let n ← d.nameOf d.naming.foreignKey [("table", t.name), ("n", toString i)]
    let key := ",".intercalate fk.cols
    items := items ++ [fill tmpl.foreignKey [("name", q n), ("columns", cols fk.cols), ("refTable", q fk.table),
      ("refColumns", cols fk.refCols), ("onDelete", ← d.onDeleteOf fk.onDelete)]]
    names := names ++ [⟨n, t.name, ⟨"foreign-key", s!"{key}->{fk.table}"⟩ ::
      (if fk.onDelete == .restrict then [⟨"restrict", s!"{t.name}.{key}->{fk.table}"⟩] else []), "foreignKey"⟩]
  let checks := store.filter fun | .notNull _ => false | _ => true
  for (c, i) in checks.zipIdx 1 do
    let n ← d.nameOf d.naming.check [("table", t.name), ("n", toString i)]
    items := items ++ [fill tmpl.check [("name", q n), ("expr", ← d.checkExpr c)]]
    names := names ++ [⟨n, t.name, [⟨"check", c.id t.name⟩], "check"⟩]
  return (fill tmpl.createTable [("table", q t.name), ("items", tmpl.itemSep.intercalate items)],
    names, app.map (Check.id t.name))

/-- Render tables, in order, for a store. -/
def render (d : StoreDialect) (tables : List Table) : Except String Rendered := do
  let parts ← tables.mapM d.renderTable
  return ⟨parts.map (·.1), parts.flatMap (·.2.1), parts.flatMap (·.2.2)⟩

/-- The core refusal a store's report stands for: the code it reported and
the name it gave (a constraint, or what `naming.notNull` makes), for an
`insert` or a `delete`. Errors are tried in order among those with the
code and operation, so one code can stand for several reasons (a primary
or a unique key). `none` when the dialect doesn't know the code or
the name. -/
def refusal (d : StoreDialect) (r : Rendered) (op code name : String) : Option Refusal :=
  let named := r.names.find? (·.name == name)
  (d.errors.filter fun e => e.code == code && (e.on == "any" || e.on == op)).firstM fun e =>
    if !e.lookup then some ⟨e.reason, name⟩
    else named.bind fun n =>
      if e.kind.all (· == n.kind) then n.refusals.find? (·.reason == e.reason) else none

/-! ## Issues -/

/-- `TR0801`: a template names a placeholder it is never given. -/
def issues (d : StoreDialect) : List String :=
  let t := d.templates
  let col := ["column"]
  let checks : List (String × String × List String) :=
    (d.checks.range.map fun b => [("checks.range.min", b.min, col ++ ["min"]), ("checks.range.max", b.max, col ++ ["max"])]).getD [] ++
    (d.checks.length.map fun b => [("checks.length.min", b.min, col ++ ["min"]), ("checks.length.max", b.max, col ++ ["max"])]).getD [] ++
    (d.checks.multipleOf.map fun s => [("checks.multipleOf", s, col ++ ["n"])]).getD [] ++
    (d.checks.pattern.map fun p => [("checks.pattern.expr", p.expr, col ++ ["regex"])]).getD [] ++
    (d.checks.oneOf.map fun s => [("checks.oneOf", s, col ++ ["values"])]).getD [] ++
    (d.checks.equals.map fun s => [("checks.equals", s, col ++ ["value"])]).getD []
  let all : List (String × String × List String) := [
    ("templates.createTable", t.createTable, ["table", "items"]),
    ("templates.column", t.column, ["column", "type", "notNull"]),
    ("templates.primaryKey", t.primaryKey, ["name", "columns"]),
    ("templates.unique", t.unique, ["name", "columns"]),
    ("templates.foreignKey", t.foreignKey, ["name", "columns", "refTable", "refColumns", "onDelete"]),
    ("templates.check", t.check, ["name", "expr"]),
    ("templates.insert", t.insert, ["table", "columns", "values"]),
    ("templates.delete", t.delete, ["table", "key"]),
    ("templates.select", t.select, ["table", "columns", "order"]),
    ("templates.param", t.param, ["n"]),
    ("templates.keyEq", t.keyEq, ["column", "param"]),
    ("templates.orderBy", t.orderBy, ["column"]),
    ("templates.orderText", t.orderText, ["column"]),
    ("naming.primaryKey", d.naming.primaryKey, ["table"]),
    ("naming.unique", d.naming.unique, ["table", "n"]),
    ("naming.foreignKey", d.naming.foreignKey, ["table", "n"]),
    ("naming.check", d.naming.check, ["table", "n"]),
    ("naming.notNull", d.naming.notNull, ["table", "column"])] ++ checks
  all.flatMap fun (where_, tmpl, keys) =>
    (placeholders tmpl).filter (!keys.contains ·) |>.map fun k =>
      s!"TR0801 dialect {d.id}: {where_} names {"{"}{k}{"}"}, which it is never given"

/-! ## JSON -/

/-- Drop `null` members, which stand for options left out. -/
partial def dropNulls : Json → Json
  | .obj kvs => Json.mkObj (kvs.foldl (fun acc k v => if v.isNull then acc else acc ++ [(k, dropNulls v)]) [])
  | .arr xs => .arr (xs.map dropNulls)
  | j => j

def toJson (d : StoreDialect) : Json :=
  dropNulls (Json.mergeObj (Json.mkObj [("format", Json.str format)]) (Lean.toJson d))

def fromJson? (j : Json) : Except String StoreDialect := do
  let f ← j.getObjValAs? String "format"
  if f != format then throw s!"expected {format}, got {f}"
  Lean.fromJson? j

def refusalJson (r : Refusal) : Json := Json.mkObj [("reason", Json.str r.reason), ("detail", Json.str r.detail)]

def Rendered.toJson (r : Rendered) : Json :=
  Json.mkObj [
    ("setup", Json.arr (r.setup.map Json.str).toArray),
    ("names", Json.arr (r.names.map (fun n => Json.mkObj [("name", Json.str n.name), ("table", Json.str n.table),
      ("refusals", Json.arr (n.refusals.map refusalJson).toArray), ("kind", Json.str n.kind)])).toArray),
    ("app", Json.arr (r.app.map Json.str).toArray)]

end StoreDialect
end Tribrach
