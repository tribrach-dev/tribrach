import SpecKit

/-!
# Basics: dates, money, JSON helpers

* Dates are `"YYYY-MM-DD"` strings in the case; inside the model they are day
  numbers (days since 1970-01-01), so "on or before" is `≤`.
* Money is kept in units of 1/100000 of a dollar (`SCALE`), so every percentage
  in the statutes (3%, 39.6%, 80%, 6%) is computed exactly. A tax is rounded to
  whole dollars only at the very end.
-/

namespace Law

open Lean (Json JsonNumber)
open SpecKit

/-- One dollar, in model units. -/
def SCALE : Int := 100000

def dollars (n : Int) : Int := n * SCALE

/-! ## Dates -/

def daysFromCivil (y0 m d : Int) : Int :=
  let y := if m ≤ 2 then y0 - 1 else y0
  let era := y / 400
  let yoe := y - era * 400
  let mp := (m + 9) % 12
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

def civilFromDays (z0 : Int) : Int × Int × Int :=
  let z := z0 + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  ((if m ≤ 2 then y + 1 else y), m, d)

def yearOf (day : Int) : Int := (civilFromDays day).1

def jan1 (y : Int) : Int := daysFromCivil y 1 1
def dec31 (y : Int) : Int := daysFromCivil y 12 31
def daysInYear (y : Int) : Int := dec31 y - jan1 y + 1

def showDate (day : Int) : String :=
  let (y, m, d) := civilFromDays day
  let pad (n : Int) : String := if n < 10 then s!"0{n}" else s!"{n}"
  s!"{y}-{pad m}-{pad d}"

def trimStr (s : String) : String := s.trimAscii.toString

def parseDate (s : String) : Except String Int :=
  match (trimStr s).splitOn "-" with
  | [ys, ms, ds] =>
    match ys.toInt?, ms.toInt?, ds.toInt? with
    | some y, some m, some d =>
      let n := daysFromCivil y m d
      if civilFromDays n == (y, m, d) then pure n
      else throw s!"'{s}' is not a real calendar date (use YYYY-MM-DD)"
    | _, _, _ => throw s!"'{s}' is not a date (use YYYY-MM-DD)"
  | _ => throw s!"'{s}' is not a date (use YYYY-MM-DD)"

/-! ## Money -/

def moneyOfNum (n : JsonNumber) : Int := (n.mantissa * SCALE) / ((10 : Int) ^ n.exponent)

def groupDigits (n : Nat) : String :=
  let s := toString n
  let cs := s.toList.reverse
  let rec go : List Char → Nat → List Char
    | [], _ => []
    | c :: rest, i => (if i > 0 && i % 3 == 0 then [',', c] else [c]) ++ go rest (i + 1)
  String.ofList (go cs 0).reverse

/-- `$12,345.67`, with more decimals only if the amount needs them. -/
def showMoney (x : Int) : String :=
  let a := x.natAbs
  let whole := a / 100000
  let frac := a % 100000
  let digits := (toString (frac + 100000)).toList.drop 1   -- 5 digits
  let ext := ((digits.drop 2).reverse.dropWhile (· == '0')).reverse
  let ds := digits.take 2 ++ ext
  s!"{if x < 0 then "-" else ""}${groupDigits whole}.{String.ofList ds}"

/-- Round to whole dollars, halves up (a tax is stated in whole dollars). -/
def roundDollars (x : Int) : Int := (x + SCALE / 2) / SCALE

/-- `permille` is a rate in thousandths: 396 means 39.6%. -/
def ratePart (x : Int) (permille : Int) : Int := x * permille / 1000

def showRate (permille : Int) : String :=
  let w := permille / 10
  let f := permille % 10
  if f == 0 then s!"{w}%" else s!"{w}.{f}%"

/-! ## JSON -/

def optDate (j : Json) (k : String) : Except String (Option Int) :=
  if isNull j k then pure none
  else do
    let s ← getStr j k
    match parseDate s with
    | .ok d => pure (some d)
    | .error e => throw s!"\"{k}\": {e}"

/-- A money amount (number, dollars); `none` when absent or null. -/
def optMoney (j : Json) (k : String) : Except String (Option Int) :=
  match j.getObjVal? k with
  | .ok (.num n) => pure (some (moneyOfNum n))
  | .ok .null => pure none
  | .ok _ => throw s!"\"{k}\" must be a number of dollars"
  | .error _ => pure none

def moneyOr (j : Json) (k : String) (d : Int) : Except String Int := do
  pure ((← optMoney j k).getD d)

def boolOr (j : Json) (k : String) (d : Bool) : Except String Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => pure b
  | .ok .null => pure d
  | .ok _ => throw s!"\"{k}\" must be true or false"
  | .error _ => pure d

def strOr (j : Json) (k : String) (d : String) : String := (optStr j k).getD d

def arrOr (j : Json) (k : String) : Except String (Array Json) :=
  match j.getObjVal? k with
  | .ok .null => pure #[]
  | .ok (.arr a) => pure a
  | .ok _ => throw s!"\"{k}\" must be a list"
  | .error _ => pure #[]

/-- Lower-case with spaces and hyphens turned into underscores. -/
def norm (s : String) : String :=
  String.map (fun c => if c == ' ' || c == '-' then '_' else c.toLower) (trimStr s)

def enumerate {α : Type} (xs : List α) : List (Nat × α) := (List.range xs.length).zip xs

def uniq (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

end Law
