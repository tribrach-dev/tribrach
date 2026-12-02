import Tribrach.Schema
import Tribrach.Version
import Std.Data.DTreeMap.Internal.WF.Lemmas

/-!
# Wire codecs: Lean values to JSON and back

A `Codec α` puts three views of one message type side by side: its JSON
Schema shape (`ty`), how a Lean value is written (`enc`), and how JSON is
read back (`dec`). Codecs are built from small pieces, so a message is
described once:

```
def StartRequest.codec : Codec StartRequest :=
  Obj.build StartRequest.mk
    |>.field "zone" (Codec.str (minLen := some 1)) (·.zone)
    |>.field "minutes" (Codec.nat (min := some 15) (max := some 240) (multipleOf := some 15)) (·.minutes)
    |>.codec
```

Every decoder first runs `ty.check` and only then reads the value, so a
decoder accepts exactly what the exported schema accepts, as long as each
piece can read whatever its shape allows. `Codec.agrees` and
`Codec.roundtrips` check both properties on examples; the parking example
runs them on its vectors and on mutated JSON.

The wire mapping lives here, not in the model: field names, optional versus
absent, whole numbers as decimal strings (`Codec.decimal`), and instants as
RFC 3339 text (`Codec.instant`, seconds since 1970 in Lean).
-/

open Lean

namespace Tribrach
namespace Wire

open Schema

/-! ## Instants -/

/-- Days since 1970-01-01 for a proleptic Gregorian date. Given a day past
the end of its month it would roll over, but `parseInstant?` only passes it
days that exist (`Pat.calendar`). -/
def daysFromCivil (y m d : Int) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let mp := (m + 9) % 12
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- The (year, month, day) of day `doe` (0 to 146096) of a 400-year era
that starts on 1 March of year 0. -/
def civilOfEraDay (doe : Int) : Int × Int × Int :=
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (if m ≤ 2 then yoe + 1 else yoe, m, d)

/-- The (year, month, day) of a day number from `daysFromCivil`. -/
def civilFromDays (z : Int) : Int × Int × Int :=
  let z := z + 719468
  let (y, m, d) := civilOfEraDay (z % 146097)
  (y + z / 146097 * 400, m, d)

/-- The calendar repeats every 400 years (146,097 days): checking one era
checks them all. -/
theorem civilFromDays_period (z : Int) :
    civilFromDays (z + 146097) =
      ((civilFromDays z).1 + 400, (civilFromDays z).2.1, (civilFromDays z).2.2) := by
  have hm : (z + 146097 + 719468) % 146097 = (z + 719468) % 146097 := by omega
  have hd : (z + 146097 + 719468) / 146097 = (z + 719468) / 146097 + 1 := by omega
  simp only [civilFromDays, hm, hd]
  congr 1; omega

theorem daysFromCivil_period (y m d : Int) :
    daysFromCivil (y + 400) m d = daysFromCivil y m d + 146097 := by
  simp only [daysFromCivil]
  split <;> omega

private def pad (width : Nat) (n : Int) : String :=
  let s := toString n.natAbs
  "".pushn '0' (width - s.length) ++ s

/-- The first and last second `Codec.instant` reads and writes: years 0000
to 9999 in UTC. `Pat.instant` refuses an offset that would leave them. -/
def instantMin : Int := daysFromCivil 0 1 1 * 86400
def instantMax : Int := daysFromCivil 9999 12 31 * 86400 + 86399

/-- RFC 3339 in UTC, to the second: `2026-11-26T19:30:00Z`. -/
def formatInstant (t : Int) : String :=
  let days := t / 86400
  let secs := t % 86400
  let (y, m, d) := civilFromDays days
  s!"{pad 4 y}-{pad 2 m}-{pad 2 d}T{pad 2 (secs / 3600)}:{pad 2 (secs % 3600 / 60)}:{pad 2 (secs % 60)}Z"

private def num (s : String) (start len : Nat) : Int :=
  (((s.drop start).take len).toString.toNat?.getD 0 : Nat)

/-- Seconds since 1970 for any string `Pat.instant` accepts, after applying
its offset. A day that doesn't exist, such as 30 February, is `none`. -/
def parseInstant? (s : String) : Option Int :=
  if !Pat.instant.check s then none else
  let wall := daysFromCivil (num s 0 4) (num s 5 2) (num s 8 2) * 86400
    + num s 11 2 * 3600 + num s 14 2 * 60 + num s 17 2
  if s.length == 20 then some wall  -- ends in Z
  else
    let off := num s 20 2 * 3600 + num s 23 2 * 60
    some (if s.toList[19]? == some '+' then wall - off else wall + off)

/-! ## Codecs -/

/-- A message type's shape, writer and reader. -/
structure Codec (α : Type) where
  ty : Ty
  enc : α → Json
  /-- Reads JSON; `none` when it doesn't have the shape `ty`. -/
  dec : Json → Option α

namespace Codec

/-- A decoder that checks the shape first, then reads. -/
def guarded (ty : Ty) (read : Json → Option α) : Json → Option α :=
  fun j => if ty.check j then read j else none

def bool : Codec Bool where
  ty := .bool
  enc := Json.bool
  dec := guarded .bool fun j => j.getBool?.toOption

def int (min max : Option Int := none) (multipleOf : Option Nat := none) : Codec Int :=
  let ty := Ty.int min max multipleOf
  { ty, enc := fun i => Lean.toJson i,
    dec := guarded ty fun | .num n => asInt? n | _ => none }

/-- A natural number; the minimum is at least 0. -/
def nat (min max : Option Nat := none) (multipleOf : Option Nat := none) : Codec Nat :=
  let ty := Ty.int (some ((min.getD 0 : Nat) : Int)) (max.map fun n => (n : Int)) multipleOf
  { ty, enc := fun n => Lean.toJson n,
    dec := guarded ty fun | .num n => (asInt? n).map Int.toNat | _ => none }

def str (minLen maxLen : Option Nat := none) (pat : Option Pat := none) : Codec String :=
  let ty := Ty.str minLen maxLen pat
  { ty, enc := Json.str, dec := guarded ty fun j => j.getStr?.toOption }

/-- A whole number written as a decimal string, such as money in minor units. -/
def decimal (min max : Option Int := none) : Codec Int :=
  let ty := Ty.decimal min max
  { ty, enc := fun i => Json.str (toString i),
    dec := guarded ty fun j => j.getStr?.toOption >>= String.toInt? }

/-- Seconds since 1970, written as RFC 3339 in UTC. Reading accepts any
offset; writing covers years 0001 to 9999. -/
def instant : Codec Int :=
  let ty := Ty.str (pat := some .instant)
  { ty, enc := fun t => Json.str (formatInstant t),
    dec := guarded ty fun j => j.getStr?.toOption >>= parseInstant? }

/-- One of a fixed set of names, each standing for a value. -/
def enum [BEq α] [Inhabited α] (cases : List (String × α)) : Codec α :=
  let ty := Ty.enum (cases.map (·.1))
  { ty,
    enc := fun a => Json.str ((cases.find? (·.2 == a)).map (·.1) |>.getD ""),
    dec := guarded ty fun j => j.getStr?.toOption >>= fun s => cases.lookup s }

/-- The same JSON read as another type: `f` after reading, `g` before
writing. Round trips need `f (g b) = b`. -/
def map (c : Codec α) (f : α → β) (g : β → α) : Codec β :=
  { ty := c.ty, enc := c.enc ∘ g, dec := fun j => (c.dec j).map f }

/-- Adds a description for people. -/
def doc (text : String) (c : Codec α) : Codec α := { c with ty := .doc text c.ty }

/-- Whether `dec` accepts exactly the JSON that `ty.check` accepts, on these
samples. -/
def agrees (c : Codec α) (samples : List Json) : Bool :=
  samples.all fun j => c.ty.check j == (c.dec j).isSome

/-- Whether writing then reading gives each value back, and what is written
has the shape. -/
def roundtrips [BEq α] (c : Codec α) (values : List α) : Bool :=
  values.all fun a => c.ty.check (c.enc a) && c.dec (c.enc a) == some a

end Codec

/-! ## Objects and tagged unions -/

/-- An object being described field by field. `α` is the message type,
`β` what the fields read so far build (a constructor still waiting for the
rest of its arguments). -/
structure Obj (α β : Type) where
  fields : List (String × Ty × Bool)
  enc : α → List (String × Json)
  /-- Reads the fields; the caller has already checked the shape. -/
  read : Json → Option β

namespace Obj

/-- Start with the constructor. -/
def build (mk : β) : Obj α β := ⟨[], fun _ => [], fun _ => some mk⟩

/-- A required field. -/
def field (o : Obj α (β → γ)) (name : String) (c : Codec β) (get : α → β) : Obj α γ where
  fields := o.fields ++ [req name c.ty]
  enc a := o.enc a ++ [(name, c.enc (get a))]
  read j := do
    let f ← o.read j
    let v ← (j.getObjVal? name).toOption >>= c.dec
    pure (f v)

/-- An optional field: absent when the value is `none`. A JSON `null` is not
absent; it must have the field's shape like any other value. -/
def optional (o : Obj α (Option β → γ)) (name : String) (c : Codec β) (get : α → Option β) :
    Obj α γ where
  fields := o.fields ++ [opt name c.ty]
  enc a := o.enc a ++ ((get a).map (fun v => [(name, c.enc v)])).getD []
  read j := do
    let f ← o.read j
    match j.getObjVal? name with
    | .ok v => pure (f (some (← c.dec v)))
    | .error _ => pure (f none)

/-- The codec for a finished object. -/
def codec (o : Obj α α) : Codec α :=
  let ty := Ty.obj o.fields
  { ty, enc := fun a => Json.mkObj (o.enc a), dec := Codec.guarded ty o.read }

end Obj

/-! ### Closed objects refuse what they don't name

An object type lists its fields and nothing else may appear, so a reader
never quietly drops a field it doesn't know: the whole message is refused.
This is what lets an old reader be trusted with a newer writer's messages
(`Tribrach.ReadsOrRefuses`). -/

/-- A key the tree finds is one of its entries. -/
theorem get?_mem_toListModel {t : Std.DTreeMap.Internal.Impl String (fun _ => Json)}
    {k : String} {v : Json} (h : Std.DTreeMap.Internal.Impl.Const.get? t k = some v) :
    ⟨k, v⟩ ∈ t.toListModel := by
  induction t with
  | leaf => simp [Std.DTreeMap.Internal.Impl.Const.get?] at h
  | inner _ k' _ l r ihl ihr =>
    unfold Std.DTreeMap.Internal.Impl.Const.get? at h
    split at h
    · simp [ihl h]
    · simp [ihr h]
    · rename_i he
      have : k = k' := Std.LawfulEqOrd.eq_of_compare he
      subst this; cases h; simp

/-- An object with a key the type doesn't name fails the type. -/
theorem _root_.Tribrach.Schema.Ty.check_obj_unknown {fs : List (String × Ty × Bool)}
    {kvs : Std.TreeMap.Raw String Json compare} {k : String} {v : Json}
    (hk : (Json.obj kvs).getObjVal? k = .ok v) (hn : fs.all (·.1 != k)) :
    Ty.check (.obj fs) (.obj kvs) = false := by
  have hg : kvs[k]? = some v := by
    simp only [Json.getObjVal?] at hk
    split at hk
    · rename_i h; cases hk; exact h
    · cases hk
  have hall : kvs.all (fun k _ => fs.any (·.1 == k)) = false := by
    show kvs.inner.inner.all _ = false
    rw [Std.DTreeMap.Internal.Impl.all_eq_all_toListModel, List.all_eq_false]
    refine ⟨⟨k, v⟩, get?_mem_toListModel hg, ?_⟩
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hn
    simp only [Bool.not_eq_true, List.any_eq_false, beq_iff_eq]
    exact fun x hx he => hn x hx he
  simp [Ty.check, hall]

/-- An object reader refuses any message with a key it doesn't name. -/
theorem Obj.codec_refuses_unknown (o : Obj α α) {j : Json} {k : String} {v : Json}
    (hk : j.getObjVal? k = .ok v) (hn : o.fields.all (·.1 != k)) : o.codec.dec j = none := by
  cases j with
  | obj kvs => simp [Obj.codec, Codec.guarded, Ty.check_obj_unknown hk hn]
  | _ => simp [Json.getObjVal?] at hk

/-- One case of a tagged union. -/
structure Case (α : Type) where
  name : String
  fields : List (String × Ty × Bool)
  enc? : α → Option (List (String × Json))
  read : Json → Option α

/-- A case whose fields build a `β`; `proj` picks the case out of an `α`,
`inj` puts it back. -/
def Obj.case (name : String) (o : Obj β β) (proj : α → Option β) (inj : β → α) : Case α where
  name := name
  fields := o.fields
  enc? a := (proj a).map o.enc
  read j := (o.read j).map inj

/-- A case with no fields. -/
def Case.unit (name : String) (is : α → Bool) (val : α) : Case α where
  name := name
  fields := []
  enc? a := if is a then some [] else none
  read _ := some val

/-- A tagged union: the `tag` field names the case. -/
def Codec.tagged (tag : String) (cases : List (Case α)) : Codec α :=
  let ty := Schema.tagged tag (cases.map fun c => (c.name, c.fields))
  { ty,
    enc := fun a =>
      match cases.findSome? (fun c => (c.enc? a).map (c.name, ·)) with
      | some (n, kvs) => Json.mkObj ((tag, Json.str n) :: kvs)
      | none => Json.null,
    dec := Codec.guarded ty fun j => do
      let n ← (j.getObjValAs? String tag).toOption
      let c ← cases.find? (·.name == n)
      c.read j }

/-! ## Exchanges

`tribrach.exchanges.v1` records what a service does with real messages, for
hosts to replay against their handlers: what the server is given besides the
request (`given`: a clock, ids, stubbed answers), the request, the calls it
makes to other services with their answers, and the HTTP status and response.
A status of 400 means the request doesn't decode; such cases have no calls
and no response. Hosts compare responses with the JSON equality of
`tests/conformance/replay.json`.
-/

/-- A call to another service, with the answer it got. -/
structure Call where
  contract : String
  request : Json
  response : Json

structure Exchange where
  id : String
  given : Json := Json.mkObj []
  request : Json
  status : Nat := 200
  calls : List Call := []
  response : Option Json := none

def Exchange.toJson (x : Exchange) : Json :=
  Json.mkObj ([("id", Json.str x.id), ("given", x.given), ("request", x.request),
    ("status", Lean.toJson x.status),
    ("calls", Json.arr (x.calls.map fun c => Json.mkObj [("contract", Json.str c.contract),
      ("request", c.request), ("response", c.response)]).toArray)]
    ++ (x.response.map fun r => [("response", r)]).getD [])

/-- The exchanges of one contract version, as a file to export. -/
def exchangesFile (contract : String) (version : Nat) (cases : List Exchange) (path : String) :
    Export.File :=
  { path, text := Schema.renderJson (Json.mkObj [
      ("format", Json.str "tribrach.exchanges.v1"), ("contract", Json.str contract),
      ("version", Lean.toJson version),
      ("cases", Json.arr (cases.map Exchange.toJson).toArray)])
      ["format", "contract", "version", "cases", "id", "given", "request", "status", "calls",
       "response"] ++ "\n" }

/-! ## Versions on the wire

`tribrach.versions.v1` shows hosts what a `Tribrach.Version` means for one
message on the wire, so they can check their old and new readers against it.
Each case is a message as the new revision writes it (`new`) and the same
value as the old revision writes it (`old`), or `old: null` when the old
revision can't hold the value. A host checks, for every case:

* a case with `old`: the new reader reads `old` and writes back `new` (an old
  writer's message means what `upgrade` says), and the old reader reads `new`
  and writes back `old` (an old reader of a new message gets what
  `downgrade?` says, nothing lost);
* a case with `old: null`: the new reader reads `new`, and the old reader
  refuses it.

One pair covers both directions because a new value has an old form exactly
when it is the upgrade of that form (`Version.downgrade_some_iff`). Messages
are compared with the JSON equality of `tests/conformance/replay.json`.
-/

/-- The wire cases of a version, from old and new sample values: each old
sample with its upgrade, then each new sample not already covered, with its
old form if it has one. -/
def versionCases (v : Version Old New) (oldC : Codec Old) (newC : Codec New)
    (olds : List Old) (news : List New) : List (Json × Option Json) := Id.run do
  let mut out : Array (Json × Option Json) := #[]
  let mut seen : Std.HashSet String := {}
  let all := olds.map (fun o => (newC.enc (v.upgrade o), some (oldC.enc o))) ++
    news.map (fun n => (newC.enc n, (v.downgrade? n).map oldC.enc))
  for (n, o) in all do
    let key := n.compress
    unless seen.contains key do
      seen := seen.insert key
      out := out.push (n, o)
  return out.toList

/-- Whether Lean's own codecs agree with the version on these samples: the
new reader reads each old message as its upgrade, and the old reader reads
each new message as its `downgrade?`. Use it in a `#guard` next to the
export, so a file is never written that Lean's codecs would fail. -/
def versionAgrees [BEq Old] [BEq New] (v : Version Old New) (oldC : Codec Old)
    (newC : Codec New) (olds : List Old) (news : List New) : Bool :=
  olds.all (fun o => newC.dec (oldC.enc o) == some (v.upgrade o)) &&
    news.all (fun n => oldC.dec (newC.enc n) == v.downgrade? n)

/-- A `tribrach.versions.v1` file: the cases of one message of one contract,
from revision `older` to `newer`. `lean` names the `Version`. -/
def versionsFile (contract message : String) (older newer : Nat) (oldSchema newSchema : String)
    (lean : String) (cases : List (Json × Option Json)) (path : String) : Export.File :=
  { path, text := Schema.renderJson (Json.mkObj [
      ("format", Json.str "tribrach.versions.v1"), ("contract", Json.str contract),
      ("message", Json.str message), ("from", Lean.toJson older), ("to", Lean.toJson newer),
      ("schemas", Json.mkObj [("old", Json.str oldSchema), ("new", Json.str newSchema)]),
      ("lean", Json.str lean),
      ("cases", Json.arr (cases.map fun (n, o) =>
        Json.mkObj [("new", n), ("old", o.getD Json.null)]).toArray)])
      ["format", "contract", "message", "from", "to", "schemas", "lean", "cases", "new",
       "old"] ++ "\n" }

section Checks
#guard formatInstant 0 == "1970-01-01T00:00:00Z"
#guard formatInstant 1795721362 == "2026-11-26T19:29:22Z"
#guard parseInstant? "2026-11-26T11:29:22-08:00" == some 1795721362
#guard parseInstant? "2026-11-27T00:59:22+05:30" == some 1795721362
#guard parseInstant? "2026-02-30T00:00:00Z" == none
#guard parseInstant? "2028-02-29T00:00:00Z" == some 1835395200
#guard parseInstant? "2026-11-26T19:29:22.5Z" == none
#guard formatInstant instantMin == "0000-01-01T00:00:00Z"
#guard parseInstant? "0000-01-01T00:00:00+01:00" == none
#guard parseInstant? "9999-12-31T23:30:00-01:00" == none
#guard parseInstant? "0000-01-01T01:00:00+01:00" == some instantMin
#guard parseInstant? "9999-12-31T22:59:59-01:00" == some instantMax
#guard formatInstant instantMax == "9999-12-31T23:59:59Z"
#guard formatInstant (-1) == "1969-12-31T23:59:59Z"
-- Every 997,331 seconds from year 0 to 9999 (about 316,000 instants).
#guard (List.range ((instantMax - instantMin).toNat / 997331 + 1)).all fun i =>
  let t := instantMin + 997331 * i
  parseInstant? (formatInstant t) == some t
-- Every day of one 400-year era (years 2000 to 2399) is a day that exists
-- and converts back to the same day number; with the two `_period`
-- theorems this holds for every era.
#guard (List.range 146097).all fun i =>
  let z := daysFromCivil 2000 3 1 + i
  let (y, m, d) := civilFromDays z
  1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ (Pat.daysInMonth y.toNat m.toNat : Int) && daysFromCivil y m d == z
-- And the other way: in that era, a (year, month, day) converts to a day
-- number and back unchanged exactly when the calendar check accepts it, so
-- `Pat.calendar` refuses precisely the days that would roll over.
#guard (List.range 400).all fun i => (List.range 12).all fun mi => (List.range 31).all fun di =>
  let y : Int := 2000 + i
  let (m, d) : Int × Int := (mi + 1, di + 1)
  (civilFromDays (daysFromCivil y m d) == (y, m, d)) == decide (d ≤ Pat.daysInMonth y.toNat m.toNat)
#guard Codec.decimal.dec "9007199254740993" == some 9007199254740993
#guard Codec.decimal.dec "1_000" == none
end Checks

end Wire
end Tribrach
