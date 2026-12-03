import Lean.Data.Json
import Tribrach.Logic
import Tribrach.WhyNot

/-!
# SpecKit: a decision model as Datalog rules

A `SpecModel` turns one JSON situation into given facts (`encode`), then
`rules` decide. The facts whose predicate is in `decisions` are the
model's answer for that situation.
-/

namespace SpecKit

open Tribrach.Logic
open Lean (Json)

def c (s : String) : Term := .const s
def v (s : String) : Term := .var s
def fact (p : String) (args : List String := []) : Fact := { pred := p, args }
def atom (p : String) (args : List Term := []) : Atom := { pred := p, args }
def when (b : Bool) (f : Fact) : List Fact := if b then [f] else []

structure SpecModel where
  encode : Json → Except String (List Fact)
  rules : List Rule
  templates : Templates
  decisions : List String

def SpecModel.run (m : SpecModel) (input : Json) : Except String (List Fact × Result) := do
  let facts ← m.encode input
  return (facts, saturate facts m.rules)

def SpecModel.outcomes (m : SpecModel) (res : Result) : List (String × Why) :=
  let ds := res.db.filter (fun p => m.decisions.contains p.1.pred)
  let named := ds.map (fun p => (" ".intercalate (p.1.pred :: p.1.args), p.2))
  named.toArray.qsort (fun a b => a.1 < b.1) |>.toList

/-! JSON helpers. A missing key is an error for `get*`, and `none` for `opt*`. -/
def getInt (j : Json) (k : String) : Except String Int := j.getObjValAs? Int k
def getStr (j : Json) (k : String) : Except String String := j.getObjValAs? String k
def getBool (j : Json) (k : String) : Except String Bool := j.getObjValAs? Bool k
def getArr (j : Json) (k : String) : Except String (Array Json) := do (← j.getObjVal? k).getArr?
def has (j : Json) (k : String) : Bool := (j.getObjVal? k).toOption.isSome
def isNull (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => true
  | .ok _ => false
  | .error _ => true
def optStr (j : Json) (k : String) : Option String := (j.getObjValAs? String k).toOption
def optInt (j : Json) (k : String) : Option Int := (j.getObjValAs? Int k).toOption
def optBool (j : Json) (k : String) : Option Bool := (j.getObjValAs? Bool k).toOption
def strs (j : Json) (k : String) : List String :=
  match j.getObjVal? k >>= (·.getArr?) with
  | .ok a => a.toList.filterMap (fun x => x.getStr?.toOption)
  | .error _ => []

end SpecKit
