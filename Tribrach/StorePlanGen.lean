import Tribrach.StorePlan
import Tribrach.StoreDialect

/-!
# Run plans from table cases

`planOf` turns table cases (`Tribrach.Table.Step` lists, as in
`tests/conformance/tables.json`) into a run plan for one store, using its
dialect. It is the one plan generator every SQL store shares; a data pack
supplies the dialect and calls it.

For each case, every step becomes a statement with numbered parameters, and
what core's reference store does decides what the store must do:

* a step core accepts must be `ok`;
* the step core refuses must be refused with the code and constraint the
  dialect says the store reports for that refusal, and the case ends there;
* a step refused by a check the dialect leaves to the app must be `ok` in
  the store, since the store doesn't enforce it, and the case ends there;
* after a case core finishes, one query per table must give core's rows,
  every column present, sorted by primary key.
-/

namespace Tribrach
namespace StoreDialect

open Lean Table
open StorePlan (Action Expect ClaimSpec Plan)

/-- The code and constraint a store reports for a core refusal at a step on
`table`: the first error mapping for the refusal's reason and operation (and
the constraint's kind, when the mapping gives one), and the rendered
constraint that stands for it, looked for in the step's table first, since
a primary or unique key's refusal names only its columns. For reasons the
dialect reads without a lookup (an unknown table or column), the store
names the table or column itself. -/
def reportFor (d : StoreDialect) (r : Rendered) (op table : String) (ref : Refusal) :
    Option (String × Option String) := do
  let named := (r.names.find? fun n => n.table == table && n.refusals.contains ref) <|>
    r.names.find? (·.refusals.contains ref)
  let e ← d.errors.find? fun e => e.reason == ref.reason && (e.on == "any" || e.on == op) &&
    (!e.lookup || named.any fun n => e.kind.all (· == n.kind))
  if !e.lookup then return (e.code, some ref.detail)
  let n ← named
  return (e.code, some n.name)

def param (d : StoreDialect) (n : Nat) : String := fill d.templates.param [("n", toString n)]

def valueJson : Value → Json
  | .null => .null
  | .bool b => .bool b
  | .int i => Lean.toJson i
  | .text s => .str s
  | .json j => j

/-- A step as a statement and its parameters. A `migrate` step has no
statement yet (`caseOf` refuses a case with one): dialects don't render
migrations. -/
def stepAction (d : StoreDialect) : Table.Step → Action
  | .insert t row =>
    let cols := d.templates.listSep.intercalate (row.map (d.ident.apply ·.1))
    let vals := d.templates.listSep.intercalate ((List.range row.length).map (d.param <| · + 1))
    .sql (fill d.templates.insert [("table", d.ident.apply t), ("columns", cols), ("values", vals)])
      (row.map (valueJson ·.2))
  | .delete t key =>
    let eqs := (key.zipIdx 1).map fun ((c, _), i) =>
      fill d.templates.keyEq [("column", d.ident.apply c), ("param", d.param i)]
    .sql (fill d.templates.delete [("table", d.ident.apply t), ("key", d.templates.conj.intercalate eqs)])
      (key.map (valueJson ·.2))
  | .migrate _ => .sql "" []

/-- Code-point order on key values, with `null` first. -/
def Value.lt : Value → Value → Bool
  | .null, .null => false
  | .null, _ => true
  | _, .null => false
  | .int a, .int b => a < b
  | .text a, .text b => a < b
  | .bool a, .bool b => !a && b
  | _, _ => false

def keyLt : List Value → List Value → Bool
  | a :: as, b :: bs => Value.lt a b || (a == b && keyLt as bs)
  | _, _ => false

/-- The query for a table's rows and the rows core expects. -/
def selectStep (d : StoreDialect) (t : Table) (rows : List Row) : StorePlan.Step :=
  let q := d.ident.apply
  let order := t.primaryKey.map fun c =>
    let tmpl := if (t.columns.find? (·.name == c)).any (·.kind == .text) then d.templates.orderText
      else d.templates.orderBy
    fill tmpl [("column", q c)]
  let sorted := rows.mergeSort fun a b => !keyLt (keyOf b t.primaryKey) (keyOf a t.primaryKey)
  { action := .sql (fill d.templates.select [("table", q t.name),
      ("columns", d.templates.listSep.intercalate (t.columns.map (q ·.name))),
      ("order", d.templates.listSep.intercalate order)])
    expect := .rows (sorted.map fun r => Json.mkObj (t.columns.map fun c => (c.name, valueJson (r.get c.name)))) }

def stepOp : Table.Step → String
  | .insert .. => "insert"
  | .delete .. => "delete"
  | .migrate .. => "migrate"

def stepTable : Table.Step → String
  | .insert t _ | .delete t _ => t
  | .migrate _ => ""

/-- One table case as a plan case. -/
def caseOf (d : StoreDialect) (tables : List Table) (r : Rendered) (id about : String) (steps : List Table.Step) :
    Except String StorePlan.Case := do
  if steps.any (fun | .migrate _ => true | _ => false) then
    throw s!"{id}: dialects don't render migrate steps yet"
  let ok := steps.map fun s => ({ action := d.stepAction s } : StorePlan.Step)
  match runSteps tables steps with
  | .inl db =>
    return { id, about, steps := ok ++ tables.map fun t => d.selectStep t (db.rows t.name) }
  | .inr (k, ref) =>
    let some s := steps[k]? | throw s!"{id}: core refused step {k + 1}, which isn't there"
    let before := ok.take k
    if ref.reason == "check" && r.app.contains ref.detail then
      return { id, steps := before ++ [{ action := d.stepAction s }]
               about := about ++ " (the app enforces this check, so the store accepts the row)" }
    let some (code, constraint) := d.reportFor r (stepOp s) (stepTable s) ref
      | throw s!"{id}: dialect {d.id} has no report for {ref.reason} {ref.detail}"
    return { id, about, steps := before ++ [{ action := d.stepAction s, expect := .refused ref code constraint }] }

/-- A run plan for table cases on one store. -/
def planOf (d : StoreDialect) (tables : List Table) (cases : List (String × String × List Table.Step))
    (claim : ClaimSpec) (source : Option String := none) : Except String Plan := do
  let r ← d.render tables
  let cs ← cases.mapM fun (id, about, steps) => d.caseOf tables r id about steps
  return { store := d.store, dialect := d.id, servers := d.servers, source, claim, setup := r.setup, cases := cs }

end StoreDialect
end Tribrach
