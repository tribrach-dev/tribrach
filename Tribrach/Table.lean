import Lean
import Tribrach.Schema
import Tribrach.Wire

/-!
# Tables: the adapter contract

The same `Ty` that describes a message on the wire describes a row in a
store. This module turns an object type into a neutral table description
and fixes what a store adapter promises about it. There is no database code
here: adapters (in `tribrach-data`) render the description in their own
dialect and run the conformance cases against a real store.

* **Columns.** Each field becomes a column. Required fields are `NOT NULL`.
  Money (`decimal`) is an integer column, an instant is integer seconds in
  UTC, and nested values (arrays, objects, unions) are a JSON column.
* **Checks.** Every rule the type states becomes a named `Check`: ranges,
  steps, lengths, patterns, enums, constants and, for JSON columns, the
  nested shape. `Table.ofObj` keeps them in field order.
* **Keys and relationships.** A primary key, unique keys, and foreign keys
  with a delete rule (`restrict`, `cascade`, `setNull`).
* **Capabilities.** An adapter declares which checks its store enforces
  itself. `split` sends every other check to the app's decoders, and
  `split_iff` proves that a row passing both halves passes every check: no
  rule falls between the store and the decoders.
* **Behaviour.** `Db.insert` and `Db.delete` are the reference semantics
  for checks, keys and delete rules. `tests/conformance/tables.json` records
  what they do on neutral tables, and an adapter must reproduce it.

Diagnostics: `Table.issues` reports a key over a missing column (`TR0501`),
a nullable primary key column (`TR0502`), a foreign key whose target isn't
a key of the referenced table (`TR0503`), `setNull` over a required column
(`TR0504`) and two columns with one name (`TR0505`).
-/

open Lean Tribrach.Schema

namespace Tribrach
namespace Table

/-! ## Columns and values -/

/-- How a column is stored. -/
inductive Kind where
  | bool
  /-- A signed 64-bit integer. -/
  | int
  /-- Text, with lengths counted in code points. -/
  | text
  /-- Seconds since 1970-01-01T00:00:00Z, as a signed 64-bit integer. -/
  | instant
  /-- A JSON value, checked against its type by `Check.shape`. -/
  | json
  deriving BEq, Repr, Inhabited

def Kind.name : Kind → String
  | .bool => "bool" | .int => "int" | .text => "text" | .instant => "instant" | .json => "json"

/-- A stored value. -/
inductive Value where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | text (s : String)
  | json (j : Json)
  deriving BEq, Inhabited

/-- A row: column names and values. A missing column is `null`, and so is a
JSON column holding JSON `null`: stores can't tell the two apart. -/
abbrev Row := List (String × Value)

def Row.get (r : Row) (c : String) : Value :=
  match ((r.find? (·.1 == c)).map (·.2)).getD .null with
  | .json .null => .null
  | v => v

structure Column where
  name : String
  kind : Kind
  nullable : Bool
  /-- The field's type on the wire. -/
  wire : Ty
  doc : Option String := none

/-! ## Checks -/

/-- A rule on one column. Every check but `notNull` passes on `null`, as
SQL `CHECK` constraints do. -/
inductive Check where
  | notNull (col : String)
  | range (col : String) (min max : Option Int)
  | multipleOf (col : String) (n : Nat)
  | length (col : String) (min max : Option Nat)
  | pattern (col : String) (p : Pat)
  | oneOf (col : String) (values : List String)
  | equals (col : String) (v : Value)
  /-- A JSON column holds a value of this type. -/
  | shape (col : String) (ty : Ty)

def Check.col : Check → String
  | .notNull c | .range c _ _ | .multipleOf c _ | .length c _ _ | .pattern c _
  | .oneOf c _ | .equals c _ | .shape c _ => c

def Check.kindName : Check → String
  | .notNull _ => "notNull" | .range .. => "range" | .multipleOf .. => "multipleOf"
  | .length .. => "length" | .pattern .. => "pattern" | .oneOf .. => "oneOf"
  | .equals .. => "equals" | .shape .. => "shape"

/-- A stable name: `table.column.kind`. -/
def Check.id (table : String) (c : Check) : String := s!"{table}.{c.col}.{c.kindName}"

def Check.holdsOn : Check → Value → Bool
  | .notNull _, v => v != .null
  | _, .null => true
  | .range _ lo hi, .int i => lo.all (· ≤ i) && hi.all (i ≤ ·)
  | .multipleOf _ n, .int i => i % (n : Int) == 0
  | .length _ lo hi, .text s => lo.all (· ≤ s.length) && hi.all (s.length ≤ ·)
  | .pattern _ p, .text s => p.check s
  | .oneOf _ vs, .text s => vs.contains s
  | .equals _ w, v => v == w
  | .shape _ ty, .json j => ty.check j
  | _, _ => false

def Check.holds (c : Check) (r : Row) : Bool := c.holdsOn (r.get c.col)

/-! ## Capabilities -/

/-- What a store can enforce itself. Patterns are per pattern, since stores
differ in which they can express. -/
inductive Capability where
  | notNull | range | multipleOf | length
  | pattern (p : Pat)
  | oneOf | equals | shape
  | primaryKey | unique | foreignKey
  | cascade | setNull
  deriving BEq

def Capability.name : Capability → String
  | .notNull => "notNull" | .range => "range" | .multipleOf => "multipleOf"
  | .length => "length" | .pattern p => s!"pattern:{p.name}" | .oneOf => "oneOf"
  | .equals => "equals" | .shape => "shape" | .primaryKey => "primaryKey"
  | .unique => "unique" | .foreignKey => "foreignKey" | .cascade => "cascade"
  | .setNull => "setNull"

/-- Every capability an adapter can declare. -/
def Capability.all : List Capability :=
  [.notNull, .range, .multipleOf, .length] ++ Pat.all.map .pattern ++
    [.oneOf, .equals, .shape, .primaryKey, .unique, .foreignKey, .cascade, .setNull]

/-- The capability a check needs. -/
def Check.needs : Check → Capability
  | .notNull _ => .notNull | .range .. => .range | .multipleOf .. => .multipleOf
  | .length .. => .length | .pattern _ p => .pattern p | .oneOf .. => .oneOf
  | .equals .. => .equals | .shape .. => .shape

/-- Which checks the store enforces, and which stay in the app's decoders. -/
def split (caps : List Capability) (checks : List Check) : List Check × List Check :=
  checks.partition (fun c => caps.contains c.needs)

/-- **Nothing falls between the store and the decoders.** Whatever the
store's capabilities, a row passes every check exactly when it passes the
checks the store enforces and the ones left to the decoders. -/
theorem split_iff (caps : List Capability) (checks : List Check) (r : Row) :
    ((split caps checks).1.all (·.holds r) && (split caps checks).2.all (·.holds r)) =
      checks.all (·.holds r) := by
  unfold split
  induction checks with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.partition_eq_filter_filter, List.filter_cons] at ih ⊢
    by_cases h : caps.contains c.needs <;> simp [h, List.all_cons] at ih ⊢ <;>
      cases c.holds r <;> simp [ih]

/-- Every check either side holds came from the table: the store and the
decoders never add a rule of their own. -/
theorem split_mem (caps : List Capability) (checks : List Check) (c : Check) :
    c ∈ (split caps checks).1 ∨ c ∈ (split caps checks).2 ↔ c ∈ checks := by
  unfold split
  simp only [List.partition_eq_filter_filter, List.mem_filter]
  by_cases h : caps.contains c.needs <;> simp [h]

/-! ## Tables -/

inductive OnDelete where
  /-- Deleting a referenced row is refused while references remain. -/
  | restrict
  /-- Referencing rows are deleted too. -/
  | cascade
  /-- Referencing columns are set to `null`. -/
  | setNull
  deriving BEq, Repr

def OnDelete.name : OnDelete → String
  | .restrict => "restrict" | .cascade => "cascade" | .setNull => "setNull"

structure ForeignKey where
  cols : List String
  table : String
  refCols : List String
  onDelete : OnDelete := .restrict

end Table

structure Table where
  name : String
  columns : List Table.Column
  primaryKey : List String
  unique : List (List String) := []
  foreignKeys : List Table.ForeignKey := []
  checks : List Table.Check

namespace Table

/-- The seconds an instant column holds: every instant whose UTC form has a
four-digit year, 0000-01-01T00:00:00Z to 9999-12-31T23:59:59Z, which is
exactly the range whose written form `Ty.check` accepts. -/
def instantMin : Int := Wire.instantMin
def instantMax : Int := Wire.instantMax

/-- A column and its checks from one object field. -/
def column (name : String) (ty : Ty) (required : Bool) : Except String (Column × List Check) := do
  let rec unwrap : Ty → Option String → Ty × Option String
    | .doc d t, _ => unwrap t (some d)
    | t, d => (t, d)
  let (t, doc) := unwrap ty none
  let (kind, checks) ← match t with
    | .bool => pure (Kind.bool, [])
    | .int lo hi m =>
      pure (.int, (if lo.isSome || hi.isSome then [Check.range name lo hi] else []) ++
        (m.filter (· > 1)).toList.map (Check.multipleOf name))
    | .decimal lo hi => pure (.int, if lo.isSome || hi.isSome then [Check.range name lo hi] else [])
    | .str none none (some .instant) =>
      pure (.instant, [Check.range name (some instantMin) (some instantMax)])
    | .str _ _ (some .instant) => throw s!"{name}: an instant can't have length bounds"
    | .str lo hi p =>
      pure (.text, (if lo.isSome || hi.isSome then [Check.length name lo hi] else []) ++
        p.toList.map (Check.pattern name))
    | .constInt n => pure (.int, [Check.equals name (.int n)])
    | .constStr s => pure (.text, [Check.equals name (.text s)])
    | .enum vs => pure (.text, [Check.oneOf name vs])
    | t => pure (.json, [Check.shape name t])
  return ({ name, kind, nullable := !required, wire := ty, doc },
    (if required then [Check.notNull name] else []) ++ checks)

/-- A table from an object type's fields, keeping their order. -/
def ofObj (name : String) (fields : List (String × Ty × Bool)) (primaryKey : List String)
    (unique : List (List String) := []) (foreignKeys : List ForeignKey := []) : Except String Table := do
  let cols ← fields.mapM (fun (n, t, r) => column n t r)
  return { name, columns := cols.map (·.1), primaryKey, unique, foreignKeys,
           checks := cols.flatMap (·.2) }

def ofTy (name : String) (ty : Ty) (primaryKey : List String)
    (unique : List (List String) := []) (foreignKeys : List ForeignKey := []) : Except String Table :=
  match ty with
  | .obj fs => ofObj name fs primaryKey unique foreignKeys
  | .doc _ (.obj fs) => ofObj name fs primaryKey unique foreignKeys
  | _ => throw s!"{name}: a table needs an object type"

end Table

namespace Table

/-- A problem with a set of table descriptions. -/
structure Issue where
  code : String
  table : String
  message : String
  deriving Repr, BEq

def Issue.render (i : Issue) : String := s!"{i.code} table \"{i.table}\": {i.message}"

/-- Problems with tables, checked against each other. -/
def issues (tables : List Table) : List Issue :=
  tables.flatMap fun t =>
    let has (c : String) := t.columns.any (·.name == c)
    let col (c : String) := t.columns.find? (·.name == c)
    let keyCols := t.primaryKey :: t.unique ++ t.foreignKeys.map (·.cols)
    let missing := (keyCols.flatten.eraseDups.filter (!has ·)).map fun c =>
      Issue.mk "TR0501" t.name s!"a key names column {c}, which the table doesn't have; fix: add the column or drop it from the key"
    let nullablePk := (t.primaryKey.filter (fun c => (col c).any (·.nullable))).map fun c =>
      Issue.mk "TR0502" t.name s!"primary key column {c} is optional; fix: make the field required"
    let badRef := t.foreignKeys.filterMap fun fk =>
      match tables.find? (·.name == fk.table) with
      | none => some (Issue.mk "TR0503" t.name s!"a foreign key references table {fk.table}, which doesn't exist; fix: add the table or fix the name")
      | some rt =>
        if fk.cols.length == fk.refCols.length && (rt.primaryKey :: rt.unique).contains fk.refCols then none
        else some (Issue.mk "TR0503" t.name s!"foreign key {fk.cols} → {fk.table} {fk.refCols} doesn't target a key of {fk.table}; fix: reference its primary key or a unique key")
    let badSetNull := t.foreignKeys.flatMap fun fk =>
      if fk.onDelete == .setNull then
        (fk.cols.filter (fun c => (col c).any (!·.nullable))).map fun c =>
          Issue.mk "TR0504" t.name s!"setNull on required column {c}; fix: make the field optional, or use restrict or cascade"
      else []
    let dups := ((t.columns.map (·.name)).filter (fun n => (t.columns.filter (·.name == n)).length > 1)).eraseDups.map fun n =>
      Issue.mk "TR0505" t.name s!"two columns are named {n}; fix: rename one field"
    dups ++ missing ++ nullablePk ++ badRef ++ badSetNull

/-! ## Reference behaviour

A store with the table's rules all enforced, by the store or the decoders.
Adapters must agree with it on the conformance cases. -/

/-- Rows per table, in insertion order. -/
abbrev Db := List (String × List Row)

def Db.rows (db : Db) (t : String) : List Row := ((db.find? (·.1 == t)).map (·.2)).getD []

def Db.set (db : Db) (t : String) (rows : List Row) : Db :=
  if db.any (·.1 == t) then db.map (fun p => if p.1 == t then (t, rows) else p) else db ++ [(t, rows)]

/-- Why a step was refused. -/
structure Refusal where
  reason : String
  detail : String
  deriving BEq, Repr

def keyOf (r : Row) (cols : List String) : List Value := cols.map r.get

def tableNamed (tables : List Table) (n : String) : Option Table := tables.find? (·.name == n)

/-- Insert a row: unknown columns, then checks in table order, then the
primary key, unique keys and foreign keys. -/
def Db.insert (tables : List Table) (db : Db) (t : String) (row : Row) : Except Refusal Db := do
  let some tbl := tableNamed tables t | throw ⟨"unknown-table", t⟩
  if let some (c, _) := row.find? (fun p => !tbl.columns.any (·.name == p.1)) then
    throw ⟨"unknown-column", c⟩
  if let some c := tbl.checks.find? (!·.holds row) then throw ⟨"check", c.id t⟩
  let rows := db.rows t
  if rows.any (fun r => keyOf r tbl.primaryKey == keyOf row tbl.primaryKey) then
    throw ⟨"primary-key", ",".intercalate tbl.primaryKey⟩
  if let some u := tbl.unique.find? (fun u => !(keyOf row u).contains .null &&
      rows.any (fun r => keyOf r u == keyOf row u)) then
    throw ⟨"unique", ",".intercalate u⟩
  if let some fk := tbl.foreignKeys.find? (fun fk => !(keyOf row fk.cols).contains .null &&
      !(db.rows fk.table).any (fun r => keyOf r fk.refCols == keyOf row fk.cols)) then
    throw ⟨"foreign-key", s!"{",".intercalate fk.cols}->{fk.table}"⟩
  return db.set t (rows ++ [row])

/-- Delete rows, then apply every foreign key that references them, in
table order. `fuel` bounds cascade depth. -/
def deleteRows (tables : List Table) : Nat → Db → String → List Row → Except Refusal Db
  | 0, _, t, _ => throw ⟨"cascade-depth", t⟩
  | fuel + 1, db, t, gone => do
    let db := db.set t ((db.rows t).filter (fun r => !gone.contains r))
    let mut db := db
    for child in tables do
      for fk in child.foreignKeys do
        if fk.table == t then
          let refs := gone.map (keyOf · fk.refCols)
          let kids := (db.rows child.name).filter (fun r =>
            !(keyOf r fk.cols).contains .null && refs.contains (keyOf r fk.cols))
          if !kids.isEmpty then
            match fk.onDelete with
            | .restrict => throw ⟨"restrict", s!"{child.name}.{",".intercalate fk.cols}->{t}"⟩
            | .setNull =>
              db := db.set child.name ((db.rows child.name).map fun r =>
                if kids.contains r then r.map (fun p => if fk.cols.contains p.1 then (p.1, .null) else p)
                else r)
            | .cascade => db ← deleteRows tables fuel db child.name kids
    return db

/-- Delete the row with this primary key, if there is one. -/
def Db.delete (tables : List Table) (db : Db) (t : String) (key : Row) : Except Refusal Db := do
  let some tbl := tableNamed tables t | throw ⟨"unknown-table", t⟩
  let gone := (db.rows t).filter (fun r => keyOf r tbl.primaryKey == keyOf key tbl.primaryKey)
  if gone.isEmpty then return db
  deleteRows tables (tables.length + 1) db t gone

/-- A row with exactly a table's columns, in its order: columns the row
lacks are `null`, columns the table lacks are dropped. -/
def project (t : Table) (r : Row) : Row := t.columns.map fun c => (c.name, r.get c.name)

/-- Move the rows to new tables, as a schema migration does. Each kept
table keeps its rows, with new columns `null` and dropped columns gone; a
new table starts empty; a dropped table's rows go. Every row must then pass
the new tables' checks and keys, as if inserted again in table order
(parents first), so a migration that adds a check some row breaks, or a key
two rows share, is refused for the same reason an insert would be. -/
def Db.migrate (new : List Table) (db : Db) : Except Refusal Db :=
  let rows := new.flatMap fun t => (db.rows t.name).map fun r => (t.name, project t r)
  rows.foldlM (fun d (tn, r) => d.insert new tn r) (new.map (·.name, []))

/-- One step of a conformance case. `migrate` moves to a named version of
the tables; later steps use it. -/
inductive Step where
  | insert (table : String) (row : Row)
  | delete (table : String) (key : Row)
  | migrate (version : String)

def Step.apply (tables : List Table) (db : Db) : Step → Except Refusal Db
  | .insert t r => db.insert tables t r
  | .delete t k => db.delete tables t k
  | .migrate v => throw ⟨"unknown-version", v⟩

/-- Run steps until one is refused, starting from empty `tables`: the final
rows, or the step's index and the refusal. `versions` names the tables a
`migrate` step moves to (`unknown-version` otherwise). -/
def runStepsIn (versions : List (String × List Table)) (tables : List Table) (steps : List Step) :
    Db ⊕ (Nat × Refusal) :=
  let rec go : Nat → List Table → Db → List Step → Db ⊕ (Nat × Refusal)
    | _, _, db, [] => .inl db
    | i, _, db, .migrate v :: rest =>
      match versions.find? (·.1 == v) with
      | none => .inr (i, ⟨"unknown-version", v⟩)
      | some (_, ts') => match db.migrate ts' with
        | .ok db' => go (i + 1) ts' db' rest
        | .error e => .inr (i, e)
    | i, ts, db, s :: rest => match s.apply ts db with
      | .ok db' => go (i + 1) ts db' rest
      | .error e => .inr (i, e)
  go 0 tables (tables.map (·.name, [])) steps

/-- `runStepsIn` with no versions. -/
def runSteps (tables : List Table) (steps : List Step) : Db ⊕ (Nat × Refusal) :=
  runStepsIn [] tables steps

/-! ## Rows on the wire

A row is the stored form of a wire object: `rowJson` writes it back, so a
row's checks can be compared with the object type's own `Ty.check`. -/

def valueJson (col : Column) : Value → Option Json
  | .null => none
  | .bool b => some (.bool b)
  | .int i => some <| match col.kind, col.wire with
    | .instant, _ =>
      -- outside the column's range a value has no wire form
      .str (if instantMin ≤ i && i ≤ instantMax then Wire.formatInstant i else s!"out of range: {i}")
    | _, .decimal .. => .str (toString i)
    | _, .doc _ (.decimal ..) => .str (toString i)
    | _, _ => toJson i
  | .text s => some (.str s)
  | .json .null => none
  | .json j => some j

/-- The wire object a row stands for; `null` columns are absent. -/
def rowJson (t : Table) (r : Row) : Json :=
  Json.mkObj (t.columns.filterMap (fun c => (valueJson c (r.get c.name)).map (c.name, ·)))

/-! ## JSON -/

def Value.toJson : Value → Json
  | .null => .null
  | .bool b => .bool b
  | .int i => Lean.toJson i
  | .text s => .str s
  | .json j => j

def rowToJson (r : Row) : Json := Json.mkObj (r.map (fun (k, v) => (k, v.toJson)))

def optInt (k : String) : Option Int → List (String × Json)
  | some i => [(k, Lean.toJson i)]
  | none => []

def optNat (k : String) : Option Nat → List (String × Json)
  | some i => [(k, Lean.toJson i)]
  | none => []

def Check.toJson (table : String) (c : Check) : Json :=
  Json.mkObj ([("id", Json.str (c.id table)), ("kind", Json.str c.kindName), ("column", Json.str c.col),
    ("needs", Json.str c.needs.name)] ++
    match c with
    | .notNull _ => []
    | .range _ lo hi => optInt "min" lo ++ optInt "max" hi
    | .multipleOf _ n => [("n", Lean.toJson n)]
    | .length _ lo hi => optNat "min" lo ++ optNat "max" hi
    | .pattern _ p => [("pattern", Json.str p.name), ("regex", Json.str p.regex), ("tree", p.tree.toJson),
        ("calendar", Json.bool p.calendar)]
    | .oneOf _ vs => [("values", Json.arr (vs.map Json.str).toArray)]
    | .equals _ v => [("value", v.toJson)]
    | .shape _ ty => [("schema", ty.toJson)])

def Table.toJson (t : Table) : Json :=
  Json.mkObj [
    ("name", Json.str t.name),
    ("columns", Json.arr (t.columns.map (fun c => Json.mkObj ([
      ("name", Json.str c.name), ("kind", Json.str c.kind.name), ("nullable", Json.bool c.nullable)] ++
      (c.doc.map (fun d => [("doc", Json.str d)])).getD []))).toArray),
    ("primaryKey", Json.arr (t.primaryKey.map Json.str).toArray),
    ("unique", Json.arr (t.unique.map (fun u => Json.arr (u.map Json.str).toArray)).toArray),
    ("foreignKeys", Json.arr (t.foreignKeys.map (fun fk => Json.mkObj [
      ("columns", Json.arr (fk.cols.map Json.str).toArray), ("table", Json.str fk.table),
      ("refColumns", Json.arr (fk.refCols.map Json.str).toArray),
      ("onDelete", Json.str fk.onDelete.name)])).toArray),
    ("checks", Json.arr (t.checks.map (Check.toJson t.name)).toArray)]

/-- Stored rows, with `null` columns left out: a store may keep them or not. -/
def Db.toJson (db : Db) : Json :=
  Json.mkObj (db.map (fun (t, rows) => (t, Json.arr (rows.map (fun r =>
    rowToJson (r.filter (·.2 != .null)))).toArray)))

def Step.toJson : Step → Json
  | .insert t r => Json.mkObj [("insert", Json.str t), ("row", rowToJson r)]
  | .delete t k => Json.mkObj [("delete", Json.str t), ("key", rowToJson k)]
  | .migrate v => Json.mkObj [("migrate", Json.str v)]

end Table
end Tribrach
