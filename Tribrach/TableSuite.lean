import Tribrach.Table

/-!
# The table conformance suite

The neutral tables, rows and cases behind `tests/conformance/tables.json`,
as a module so that tools outside core (a data pack turning them into run
plans for a real store, for example) build on the same cases rather than
copies. `tools/TableCases.lean` writes the file from them.

Each table comes from an object type with `Table.ofTy`. For every check
there is a case whose last insert breaks it, and further cases cover primary
and unique keys, foreign keys and each delete rule; `migrateCases` move the
tables to the named `versions`. `problems` also checks
that every row's checks agree with the object type's own `Ty.check` on the
wire object the row stands for, so the table rules and the wire rules can't
drift apart.
-/

namespace Tribrach
namespace TableSuite

open Lean Tribrach Schema Table

/-! ## Neutral tables -/

def zoneTy : Ty := .obj [
  req "id" (.str (pat := some .slug)),
  req "name" (.str (some 1) (some 40)),
  req "rate" (.doc "Cents per hour." (.decimal (some 0) (some 10000))),
  req "kind" (.enum ["street", "garage"]),
  opt "opened" (.str (pat := some .instant))]

def sessionTy : Ty := .obj [
  req "id" (.str (pat := some (.hex 8))),
  req "zone" (.str (pat := some .slug)),
  req "plate" (.str (some 2) (some 8) (some .upperAlnum)),
  req "minutes" (.int (some 15) (some 240) (some 15)),
  req "started" (.str (pat := some .instant)),
  req "version" (.constInt 2),
  opt "meta" (.obj [req "source" (.enum ["app", "kiosk"]), opt "tags" (.arr (.str (some 1) (some 10)) (maxItems := some 3))])]

def receiptTy : Ty := .obj [
  req "id" (.str (pat := some (.hex 8))),
  req "session" (.str (pat := some (.hex 8))),
  req "amount" (.decimal (some 0)),
  req "paid" .bool]

def noteTy : Ty := .obj [
  req "id" (.int (some 1)),
  opt "zone" (.str (pat := some .slug)),
  req "text" (.str (some 1) (some 200))]

def build : Except String (List Table) := do
  return [
    ← Table.ofTy "zones" zoneTy ["id"],
    ← Table.ofTy "sessions" sessionTy ["id"] (unique := [["zone", "plate", "started"]])
      (foreignKeys := [{ cols := ["zone"], table := "zones", refCols := ["id"], onDelete := .cascade }]),
    ← Table.ofTy "receipts" receiptTy ["id"]
      (foreignKeys := [{ cols := ["session"], table := "sessions", refCols := ["id"], onDelete := .restrict }]),
    ← Table.ofTy "notes" noteTy ["id"]
      (foreignKeys := [{ cols := ["zone"], table := "zones", refCols := ["id"], onDelete := .setNull }])]

def tables : List Table := match build with
  | .ok ts => ts
  | .error _ => []

/-! ## Versions a migration moves to -/

def zoneTyV2 : Ty := .obj [
  req "id" (.str (pat := some .slug)),
  req "name" (.str (some 1) (some 40)),
  req "rate" (.doc "Cents per hour." (.decimal (some 0) (some 10000))),
  req "kind" (.enum ["street", "garage"]),
  opt "opened" (.str (pat := some .instant)),
  opt "capacity" (.int (some 0) (some 1000))]

def zoneTyOpened : Ty := .obj [
  req "id" (.str (pat := some .slug)),
  req "name" (.str (some 1) (some 40)),
  req "rate" (.doc "Cents per hour." (.decimal (some 0) (some 10000))),
  req "kind" (.enum ["street", "garage"]),
  req "opened" (.str (pat := some .instant))]

def replaceTable (ts : List Table) (t : Table) : List Table := ts.map fun u => if u.name == t.name then t else u

def buildVersions : Except String (List (String × List Table)) := do
  let zones2 ← Table.ofTy "zones" zoneTyV2 ["id"]
  let zonesOpened ← Table.ofTy "zones" zoneTyOpened ["id"]
  let sessionsPlate ← Table.ofTy "sessions" sessionTy ["id"] (unique := [["zone", "plate", "started"], ["plate"]])
    (foreignKeys := [{ cols := ["zone"], table := "zones", refCols := ["id"], onDelete := .cascade }])
  return [
    ("add-capacity", replaceTable tables zones2),
    ("require-opened", replaceTable tables zonesOpened),
    ("drop-notes", tables.filter (·.name != "notes")),
    ("unique-plate", replaceTable tables sessionsPlate)]

def versions : List (String × List Table) := match buildVersions with
  | .ok vs => vs
  | .error _ => []

/-! ## Rows -/

def t (s : String) : Value := .text s
def i (n : Int) : Value := .int n

def zoneA : Row := [("id", t "harbour"), ("name", t "Harbour"), ("rate", i 250), ("kind", t "street"),
  ("opened", i 1767225600)]
def zoneB : Row := [("id", t "old-mill"), ("name", t "Old Mill"), ("rate", i 0), ("kind", t "garage")]
def session1 : Row := [("id", t "0000a1b2"), ("zone", t "harbour"), ("plate", t "AB12CD"),
  ("minutes", i 60), ("started", i 1767268800), ("version", i 2),
  ("meta", .json (Json.mkObj [("source", "app"), ("tags", Json.arr #["work"])]))]
def session2 : Row := [("id", t "0000a1b3"), ("zone", t "harbour"), ("plate", t "ZZ9"),
  ("minutes", i 15), ("started", i 1767268800), ("version", i 2)]
def session3 : Row := [("id", t "0000c0de"), ("zone", t "old-mill"), ("plate", t "AB12CD"),
  ("minutes", i 240), ("started", i 1767272400), ("version", i 2)]
def receipt1 : Row := [("id", t "00000001"), ("session", t "0000a1b2"), ("amount", i 250), ("paid", .bool true)]
def note1 : Row := [("id", i 1), ("zone", t "harbour"), ("text", t "Gate closes at 22:00")]
def note2 : Row := [("id", i 2), ("text", t "General note")]

/-- A valid row per table, and the rows it needs first. -/
def base : List (String × Row × List Step) := [
  ("zones", zoneA, []),
  ("sessions", session1, [.insert "zones" zoneA]),
  ("receipts", receipt1, [.insert "zones" zoneA, .insert "sessions" session1]),
  ("notes", note1, [.insert "zones" zoneA])]

/-! ## A case per check -/

def put (r : Row) (c : String) (v : Value) : Row :=
  if r.any (·.1 == c) then r.map (fun p => if p.1 == c then (c, v) else p) else r ++ [(c, v)]

def strs (n : Nat) : List String := ["a", "A", "0"].map (fun ch => String.join (List.replicate n ch))

/-- Values that may break a check, best first. -/
def candidates : Check → Value → List Value
  | .notNull _, _ => [.null]
  | .range _ lo hi, _ => (lo.map (fun l => i (l - 1))).toList ++ (hi.map (fun h => i (h + 1))).toList
  | .multipleOf _ _, .int v => [i (v + 1), i (v - 1)]
  | .length _ lo hi, _ =>
    ((lo.filter (· > 0)).map (fun l => (strs (l - 1)).map t)).getD [] ++
      ((hi.map (fun h => (strs (h + 1)).map t)).getD [])
  | .pattern _ _, _ => ["!", "", "a b", "zz", "A-"].map t
  | .oneOf _ _, _ => [t "none-of-these"]
  | .equals _ (.int v), _ => [i (v + 1)]
  | .equals _ (.text s), _ => [t (s ++ "x")]
  | .shape _ _, _ => [.json (Json.str "x"), .json (Json.mkObj []), .json (Json.arr #[])]
  | _, _ => []

structure Case where
  id : String
  about : String
  steps : List Step

/-- The first candidate that breaks only this check, else the first that
breaks it. -/
def breakCheck (tbl : Table) (row : Row) (c : Check) : Option (Row × String) :=
  let tries := (candidates c (row.get c.col)).map (fun v => put row c.col v)
  let breaks := tries.filter (!c.holds ·)
  let only := breaks.find? (fun r => tbl.checks.all (fun d => d.id tbl.name == c.id tbl.name || d.holds r))
  match only, breaks.head? with
  | some r, _ => some (r, "only")
  | none, some r => some (r, "first")
  | none, none => none

/-- Two range cases (below and above) where both bounds exist. -/
def checkCases : List Case × List String :=
  tables.foldl (fun (acc : List Case × List String) tbl =>
    match base.find? (·.1 == tbl.name) with
    | none => (acc.1, acc.2 ++ [s!"{tbl.name}: no base row"])
    | some (_, row, pre) =>
      tbl.checks.foldl (fun (acc : List Case × List String) c =>
        match breakCheck tbl row c with
        | some (bad, _) =>
          (acc.1 ++ [{ id := c.id tbl.name, about := s!"a row that breaks {c.id tbl.name} is refused"
                       steps := pre ++ [.insert tbl.name bad] }], acc.2)
        | none => (acc.1, acc.2 ++ [s!"{c.id tbl.name}: no value breaks it"])) acc) ([], [])

/-! ## Keys, relationships and delete rules -/

def keyCases : List Case := [
  { id := "valid.rows", about := "valid rows in every table are stored in insertion order"
    steps := [.insert "zones" zoneA, .insert "zones" zoneB, .insert "sessions" session1,
      .insert "sessions" session2, .insert "sessions" session3, .insert "receipts" receipt1,
      .insert "notes" note1, .insert "notes" note2] },
  { id := "primary-key.duplicate", about := "a second row with the same primary key is refused"
    steps := [.insert "zones" zoneA, .insert "zones" (put zoneB "id" (t "harbour"))] },
  { id := "unique.duplicate", about := "a second session for the same zone, plate and start is refused"
    steps := [.insert "zones" zoneA, .insert "sessions" session1,
      .insert "sessions" (put session1 "id" (t "0000ffff"))] },
  { id := "foreign-key.missing", about := "a session in a zone that doesn't exist is refused"
    steps := [.insert "zones" zoneA, .insert "sessions" session3] },
  { id := "foreign-key.null", about := "an optional reference left null needs no target"
    steps := [.insert "notes" note2] },
  { id := "unknown-column", about := "a row with a column the table doesn't have is refused"
    steps := [.insert "zones" (put zoneB "colour" (t "red"))] },
  { id := "delete.missing", about := "deleting a key that isn't there changes nothing"
    steps := [.insert "zones" zoneA, .delete "zones" [("id", t "nowhere")]] },
  { id := "delete.cascade", about := "deleting a zone deletes its sessions"
    steps := [.insert "zones" zoneA, .insert "zones" zoneB, .insert "sessions" session1,
      .insert "sessions" session2, .insert "sessions" session3, .delete "zones" [("id", t "harbour")]] },
  { id := "delete.set-null", about := "deleting a zone sets its notes' zone to null"
    steps := [.insert "zones" zoneA, .insert "notes" note1, .insert "notes" note2,
      .delete "zones" [("id", t "harbour")]] },
  { id := "delete.restrict", about := "a session with a receipt can't be deleted"
    steps := [.insert "zones" zoneA, .insert "sessions" session1, .insert "receipts" receipt1,
      .delete "sessions" [("id", t "0000a1b2")]] },
  { id := "delete.restrict-through-cascade", about := "a cascade that reaches a restricted row is refused as a whole"
    steps := [.insert "zones" zoneA, .insert "sessions" session1, .insert "receipts" receipt1,
      .insert "notes" note1, .delete "zones" [("id", t "harbour")]] },
  { id := "delete.after-restrict-cleared", about := "once the receipt is gone the cascade goes through"
    steps := [.insert "zones" zoneA, .insert "sessions" session1, .insert "receipts" receipt1,
      .delete "receipts" [("id", t "00000001")], .delete "zones" [("id", t "harbour")]] }]

/-! ## Migrations -/

def migrateCases : List Case := [
  { id := "migrate.add-column", about := "a new optional column: rows keep their values with it null, and later rows may set it"
    steps := [.insert "zones" zoneA, .insert "notes" note1, .migrate "add-capacity",
      .insert "zones" (zoneB ++ [("capacity", i 120)])] },
  { id := "migrate.column-before-it-exists", about := "a column the tables don't have yet is refused before the migration"
    steps := [.insert "zones" (zoneB ++ [("capacity", i 120)]), .migrate "add-capacity"] },
  { id := "migrate.new-check-broken", about := "making a column required is refused when a stored row has it null"
    steps := [.insert "zones" zoneA, .insert "zones" zoneB, .migrate "require-opened"] },
  { id := "migrate.new-check-holds", about := "making a column required goes through when every stored row has it"
    steps := [.insert "zones" zoneA, .insert "sessions" session1, .migrate "require-opened"] },
  { id := "migrate.drop-table", about := "a dropped table's rows go, and the table can't be written"
    steps := [.insert "zones" zoneA, .insert "notes" note1, .migrate "drop-notes", .insert "notes" note2] },
  { id := "migrate.new-unique-broken", about := "a new unique key is refused when two stored rows share it"
    steps := [.insert "zones" zoneA, .insert "zones" zoneB, .insert "sessions" session1,
      .insert "sessions" session3, .migrate "unique-plate"] },
  { id := "migrate.unknown-version", about := "a migration to a version that isn't listed is refused"
    steps := [.insert "zones" zoneA, .migrate "nowhere"] }]

/-- The cases on one set of tables: checks, keys, relationships and delete
rules. A run plan can be made from these (`StoreDialect.planOf`). -/
def cases : List Case := checkCases.1 ++ keyCases

/-- Every case in `tables.json`, migrations last. Migration cases wait for
dialects to render `migrate` steps. -/
def allCases : List Case := cases ++ migrateCases

/-! ## Checks in Lean -/

def inserted (c : Case) : List (String × Row) :=
  c.steps.filterMap fun | .insert tn r => some (tn, r) | _ => none

/-- Each inserted row's checks agree with the object type's `Ty.check`. -/
def agreement : List String :=
  let tys : List (String × Ty) := [("zones", zoneTy), ("sessions", sessionTy), ("receipts", receiptTy), ("notes", noteTy)]
  allCases.flatMap fun c => (inserted c).filterMap fun (tn, r) =>
    match tableNamed tables tn, tys.find? (·.1 == tn) with
    | some tbl, some (_, ty) =>
      let known := r.all (fun p => tbl.columns.any (·.name == p.1))
      if !known || tbl.checks.all (·.holds r) == ty.check (rowJson tbl r) then none
      else some s!"{c.id}: {tn} row checks disagree with the wire type"
    | _, _ => some s!"{c.id}: no table {tn}"

def problems : List String :=
  (match build with | .ok _ => [] | .error e => [e]) ++
  (Table.issues tables).map (·.render) ++ checkCases.2 ++ agreement ++
  -- every check case must be refused by that check, and the key cases must
  -- cover each outcome at least once
  (match buildVersions with | .ok _ => [] | .error e => [e]) ++
  (versions.flatMap fun (v, ts) => (Table.issues ts).map (s!"{v}: " ++ ·.render)) ++
  (checkCases.1.filterMap fun c => match runSteps tables c.steps with
    | .inr (_, r) => if r.reason == "check" then none else some s!"{c.id}: refused for {r.reason}"
    | .inl _ => some s!"{c.id}: not refused")

end TableSuite
end Tribrach
