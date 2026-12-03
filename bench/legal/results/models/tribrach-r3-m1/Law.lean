import SpecKit

/-!
# Federal income tax (§§1, 2, 63, 68, 151, 152, 7703) and unemployment excise tax (§§3301, 3306)

How the model is organised (see README.md and INPUT.md):

* `encode` reads the case JSON, checks it, and turns it into given facts: names, dates, ages and
  amounts already compared (the engine has no comparisons), and the plain facts of the case.
* `rules` decide every status question, named after the subsection they come from.
* The engine allows "unless" (`neg`) only over given facts. Where a subsection says "not X" and X is
  itself decided by rules (not a surviving spouse, not married, not a qualifying child, …), `encode`
  runs the rules in `stages`: after each stage it adds the complement of what that stage decided
  (`not_surviving_spouse`, …) as a given fact, and the next stage's rules use it. The same rule
  list (all stages together) is what `./why` finally runs and explains.
* `amount` does the arithmetic from the case and the decided facts, with one trace line per step.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

namespace Tax

/-! ## Dates

Dates are day numbers. A year alone ("1999" or 1999) means 1 January for starts (birth, marriage)
and 31 December for ends (death, divorce, separation decree). -/

def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y' : Int := if m ≤ 2 then y - 1 else y
  let era : Int := (if y' ≥ 0 then y' else y' - 399) / 400
  let yoe : Int := y' - era * 400
  let mp : Int := if m > 2 then (m : Int) - 3 else (m : Int) + 9
  let doy : Int := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

def civilFromDays (z0 : Int) : Int × Int × Int :=
  let z := z0 + 719468
  let era : Int := (if z ≥ 0 then z else z - 146096) / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  ((if m ≤ 2 then y + 1 else y), m, d)

def yearOf (d : Int) : Int := (civilFromDays d).1

def addYears (d : Int) (n : Int) : Int :=
  let (y, m, dd) := civilFromDays d
  daysFromCivil (y + n) m.toNat dd.toNat

def parseDateStr (s : String) (late : Bool) : Except String Int :=
  let bad : Except String Int := throw s!"cannot read the date \"{s}\" (use \"YYYY-MM-DD\" or \"YYYY\")"
  match s.trimAscii.toString.splitOn "-" with
  | [y] =>
    match y.toInt? with
    | some yy => pure (if late then daysFromCivil yy 12 31 else daysFromCivil yy 1 1)
    | none => bad
  | [y, m, d] =>
    match y.toInt?, m.toNat?, d.toNat? with
    | some yy, some mm, some dd =>
      if 1 ≤ mm ∧ mm ≤ 12 ∧ 1 ≤ dd ∧ dd ≤ 31 then pure (daysFromCivil yy mm dd) else bad
    | _, _, _ => bad
  | _ => bad

def dateOf (x : Json) (late : Bool) : Except String Int :=
  match x with
  | Json.str s => parseDateStr s late
  | Json.num n =>
    if n.exponent == 0 then
      pure (if late then daysFromCivil n.mantissa 12 31 else daysFromCivil n.mantissa 1 1)
    else throw "a date given as a number must be a whole year"
  | _ => throw "a date must be text \"YYYY-MM-DD\" or a year"

/-! ## Money: whole numbers of millionths of a dollar, so percentages stay exact -/

def M : Int := 1000000

def moneyOf (x : Json) : Except String Int :=
  match x with
  | Json.num n => pure (n.mantissa * M / ((10 ^ n.exponent : Nat) : Int))
  | _ => throw "an amount must be a number"

def withCommas (n : Nat) : String :=
  let s := toString n
  let rec go (cs : List Char) (acc : List Char) (k : Nat) : List Char :=
    match cs with
    | [] => acc
    | ch :: rest => if k > 0 && k % 3 == 0 then go rest (ch :: ',' :: acc) (k + 1) else go rest (ch :: acc) (k + 1)
  String.ofList (go s.toList.reverse [] 0)

def fmt (x : Int) : String :=
  let a := x.natAbs
  let frac := a % 1000000
  let fs0 := ((toString (frac + 1000000)).drop 1).toString
  let fs1 := String.ofList ((fs0.toList.reverse.dropWhile (· == '0')).reverse)
  let fs := if fs1.isEmpty then "" else if fs1.length < 2 then fs1 ++ "0" else fs1
  (if x < 0 then "-" else "") ++ "$" ++ withCommas (a / 1000000) ++ (if fs.isEmpty then "" else "." ++ fs)

def usd (n : Int) : Int := n * M

/-! ## JSON helpers -/

def fld (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok .null => none
  | .ok x => some x
  | .error _ => none

def checkKeys (ctx : String) (allowed : List String) (j : Json) : Except String Unit := do
  let o ← j.getObj?
  let ks := o.toList.map (·.1)
  match ks.find? (fun k => !(allowed.contains k)) with
  | some k => throw s!"{ctx}: unknown field \"{k}\" (allowed: {", ".intercalate allowed})"
  | none => pure ()

def reqStr (ctx : String) (j : Json) (k : String) : Except String String :=
  match fld j k with
  | some (Json.str s) => pure s
  | _ => throw s!"{ctx}: missing or non-text field \"{k}\""

def rStr (ctx : String) (j : Json) (k : String) (d : String) : Except String String :=
  match fld j k with
  | none => pure d
  | some (Json.str s) => pure s
  | _ => throw s!"{ctx}: \"{k}\" must be text"

def rBool (ctx : String) (j : Json) (k : String) (d : Bool := false) : Except String Bool :=
  match fld j k with
  | none => pure d
  | some (Json.bool b) => pure b
  | _ => throw s!"{ctx}: \"{k}\" must be true or false"

def rInt (ctx : String) (j : Json) (k : String) : Except String (Option Int) :=
  match fld j k with
  | none => pure none
  | some x => match x.getInt? with
    | .ok i => pure (some i)
    | .error _ => throw s!"{ctx}: \"{k}\" must be a whole number"

def rMoney (ctx : String) (j : Json) (k : String) : Except String (Option Int) :=
  match fld j k with
  | none => pure none
  | some x => match moneyOf x with
    | .ok i => pure (some i)
    | .error e => throw s!"{ctx}: \"{k}\": {e}"

def rDate (ctx : String) (j : Json) (k : String) (late : Bool) : Except String (Option Int) :=
  match fld j k with
  | none => pure none
  | some x => match dateOf x late with
    | .ok i => pure (some i)
    | .error e => throw s!"{ctx}: \"{k}\": {e}"

/-! ## The case -/

structure Person where
  name : String
  born : Option Int := none
  age : Option Int := none
  died : Option Int := none
  gross : Int := 0
  income : Int := 0
  earned : Int := 0
  blind : Bool := false
  nra : List Int := []
  abodeHalf : Bool := false
  abodeAll : Bool := false
  abodeWith : List (String × Bool) := []   -- principal abode shared with another person of the case (over half the year?)
  sepHousehold : Bool := false
  jointReturn : Bool := false
  jointRefund : Bool := false
  depOther : Bool := false
  exemptOther : Bool := false
  qcOther : Bool := false
  committed : List (Int × Int) := []
  relation : Option String := none

structure Marriage where
  a : String
  b : String
  date : Int
  ended : Option Int
  sep : Option Int

structure Pay where
  id : String
  to : Option String
  count : Int
  amount : Int
  year : Int
  date : Option Int
  cash : Bool
  svc : String
  kind : String
  plan : Bool
  anyway : Bool
  inBusiness : Bool
  abroad : Bool
  citizen : Bool
  amEmployer : Bool
  contiguous : Bool
  alienH : Bool
  employerIs : String
  employeeIs : Option String
  from_ : Option Int
  to_ : Option Int
  survivorOf : Option Int

structure Day where
  date : Option Int
  year : Int
  ind : Int
  svc : String
  n : Int

structure Case where
  year : Int
  tp : String
  people : List Person
  marriages : List Marriage
  relations : List (String × String × String)
  jointReq : Bool
  itemize : Bool
  itemized : Int
  agiDed : Int
  maintains : Bool
  spouseItemizes : Bool
  spouseAbsent6 : Bool
  pays : List Pay
  days : List Day

def Case.startY (c : Case) : Int := daysFromCivil c.year 1 1
def Case.closeY (c : Case) : Int := daysFromCivil c.year 12 31
def Case.person? (c : Case) (n : String) : Option Person := c.people.find? (·.name == n)

def parseAbode (ctx : String) (x : Option Json) (startY closeY : Int) : Except String (Bool × Bool) :=
  let diy := closeY - startY + 1
  match x with
  | none => pure (false, false)
  | some (Json.str "all_year") => pure (true, true)
  | some (Json.str "none") => pure (false, false)
  | some (Json.num n) =>
    let twelve : Int := 12 * ((10 ^ n.exponent : Nat) : Int)
    pure (n.mantissa * 2 > twelve, n.mantissa ≥ twelve)
  | some (Json.arr a) => do
    let mut days : Int := 0
    for p in a.toList do
      checkKeys s!"{ctx} abode period" ["from", "to", "note"] p
      let f ← rDate ctx p "from" false
      let t ← rDate ctx p "to" true
      match f, t with
      | some f, some t =>
        days := days + max 0 (min t closeY - max f startY + 1)
      | _, _ => throw s!"{ctx}: each abode period needs \"from\" and \"to\""
    pure (days * 2 > diy, days == diy)
  | _ => throw s!"{ctx}: \"abode\" must be \"all_year\", \"none\", a number of months, or a list of periods with \"from\" and \"to\""

def personKeys : List String :=
  ["name", "born", "age", "died", "gross_income", "income", "earned_income", "blind", "nonresident_alien",
   "abode", "abode_with", "separate_household", "joint_return", "joint_return_only_for_refund", "dependent_of_another",
   "exemption_allowable_to_another", "qualifying_child_of_other", "committed", "relation", "note"]

def parsePerson (yr startY closeY : Int) (j : Json) : Except String Person := do
  checkKeys "a person" personKeys j
  let name ← reqStr "a person" j "name"
  let ctx := s!"person {name}"
  let born ← rDate ctx j "born" false
  let age ← rInt ctx j "age"
  let died ← rDate ctx j "died" true
  let gross ← rMoney ctx j "gross_income"
  let income ← rMoney ctx j "income"
  let earned ← rMoney ctx j "earned_income"
  let blind ← rBool ctx j "blind"
  let nra ← match fld j "nonresident_alien" with
    | none => pure []
    | some (Json.bool b) => pure (if b then [yr] else [])
    | some (Json.arr a) => a.toList.mapM (fun x => match x.getInt? with
        | .ok i => pure i
        | .error _ => throw s!"{ctx}: \"nonresident_alien\" must be true/false or a list of years")
    | _ => throw s!"{ctx}: \"nonresident_alien\" must be true/false or a list of years"
  let (ah, aa) ← parseAbode ctx (fld j "abode") startY closeY
  let abodeWith ← match fld j "abode_with" with
    | none => pure []
    | some (Json.obj kvs) => kvs.toList.mapM (fun (k, v) => do
        let (h, _) ← parseAbode s!"{ctx} abode_with {k}" (some v) startY closeY
        pure (k, h))
    | _ => throw s!"{ctx}: \"abode_with\" must be an object that maps a name to an abode"
  let sep ← rBool ctx j "separate_household"
  let jr ← rBool ctx j "joint_return"
  let jf ← rBool ctx j "joint_return_only_for_refund"
  let dep ← rBool ctx j "dependent_of_another"
  let ex ← rBool ctx j "exemption_allowable_to_another"
  let qo ← rBool ctx j "qualifying_child_of_other"
  let committed ← match fld j "committed" with
    | none => pure []
    | some (Json.arr a) => a.toList.mapM (fun p => do
        checkKeys s!"{ctx} committed period" ["from", "to", "note"] p
        let f ← rDate ctx p "from" false
        let t ← rDate ctx p "to" true
        match f, t with
        | some f, some t => pure (f, t)
        | _, _ => throw s!"{ctx}: each committed period needs \"from\" and \"to\"")
    | _ => throw s!"{ctx}: \"committed\" must be a list of periods"
  let rel ← rStr ctx j "relation" ""
  let g := gross.getD 0
  pure { name, born, age, died, gross := g, income := income.getD g, earned := earned.getD g, blind,
         nra, abodeHalf := ah, abodeAll := aa, abodeWith, sepHousehold := sep, jointReturn := jr, jointRefund := jf,
         depOther := dep || false, exemptOther := ex || dep, qcOther := qo, committed,
         relation := if rel.isEmpty then none else some rel }

def parseMarriage (people : List Person) (j : Json) : Except String Marriage := do
  checkKeys "a marriage" ["between", "date", "ended", "legally_separated", "note"] j
  let names ← match fld j "between" with
    | some (Json.arr #[Json.str a, Json.str b]) => pure (a, b)
    | _ => throw "a marriage needs \"between\": [\"Name1\", \"Name2\"]"
  for n in [names.1, names.2] do
    unless people.any (·.name == n) do throw s!"marriage: {n} is not listed in \"people\""
  let ctx := s!"marriage of {names.1} and {names.2}"
  let date ← rDate ctx j "date" false
  let ended ← rDate ctx j "ended" true
  let sep ← rDate ctx j "legally_separated" true
  -- no date given: married long before any year the case is about
  pure { a := names.1, b := names.2, date := date.getD (daysFromCivil 1900 1 1), ended, sep }

/-- Relation words, normalised. -/
def normRel (s : String) : Option String :=
  let k := String.ofList (s.trimAscii.toString.toLower.toList.map (fun ch => if ch == '_' || ch == ' ' then '-' else ch))
  if ["son", "daughter", "child"].contains k then some "child"
  else if ["stepson", "stepdaughter", "stepchild"].contains k then some "stepchild"
  else if ["father", "mother", "parent"].contains k then some "parent"
  else if ["stepfather", "stepmother", "stepparent"].contains k then some "stepparent"
  else if ["brother", "sister", "sibling"].contains k then some "sibling"
  else if ["stepbrother", "stepsister", "stepsibling"].contains k then some "stepsibling"
  else if ["nephew", "niece"].contains k then some "nephew-niece"
  else if ["aunt", "uncle"].contains k then some "aunt-uncle"
  else if ["son-in-law", "daughter-in-law", "father-in-law", "mother-in-law", "brother-in-law",
           "sister-in-law", "in-law"].contains k then some "in-law"
  else if ["grandchild", "grandson", "granddaughter", "great-grandchild", "great-grandson",
           "great-granddaughter", "descendant"].contains k then some "descendant"
  else if ["grandparent", "grandfather", "grandmother", "great-grandparent", "great-grandfather",
           "great-grandmother", "ancestor"].contains k then some "ancestor"
  else none

def parseRelations (people : List Person) (tp : String) (j : Json) :
    Except String (List (String × String × String)) := do
  let mut out : List (String × String × String) := []
  for p in people do
    match p.relation with
    | some r =>
      match normRel r with
      | some k => out := out ++ [(p.name, k, tp)]
      | none => throw s!"person {p.name}: unknown relation \"{r}\""
    | none => pure ()
  match fld j "relations" with
  | none => pure ()
  | some (Json.arr a) =>
    for x in a.toList do
      checkKeys "a relation" ["person", "is", "of", "note"] x
      let who ← reqStr "a relation" x "person"
      let kind ← reqStr "a relation" x "is"
      let k ← match normRel kind with
        | some k => pure k
        | none =>
          if ["spouse", "husband", "wife"].contains kind.toLower then
            throw "relation: marriages go in \"marriages\" (with dates), not in \"relations\""
          else throw s!"relation: unknown word \"{kind}\" (see INPUT.md for the list of words; other relatives do not matter under the statutes)"
      let ofs ← match fld x "of" with
        | some (Json.str s) => pure [s]
        | some (Json.arr b) => b.toList.mapM (fun y => match y with
            | Json.str s => pure s
            | _ => throw "relation: \"of\" must be a name or a list of names")
        | _ => throw "relation: \"of\" is required"
      for o in ofs do
        for n in [who, o] do
          unless people.any (·.name == n) do throw s!"relation: {n} is not listed in \"people\""
        out := out ++ [(who, k, o)]
  | _ => throw "\"relations\" must be a list"
  pure out

def payKeys : List String :=
  ["to", "count", "amount", "year", "date", "cash", "service", "kind", "under_plan",
   "would_have_been_paid_anyway", "in_course_of_trade_or_business", "performed", "us_citizen",
   "american_employer", "in_contiguous_country_with_agreement", "alien_h_agricultural", "employer_is",
   "employee_is", "service_from", "service_to", "survivor_of_employee_died", "note"]

def parsePay (yr : Int) (i : Nat) (j : Json) : Except String Pay := do
  let ctx := s!"payment {i + 1}"
  checkKeys ctx payKeys j
  let to ← match fld j "to" with
    | none => pure none
    | some (Json.str s) => pure (some s)
    | _ => throw s!"{ctx}: \"to\" must be a name"
  let count := (← rInt ctx j "count").getD 1
  if count < 1 then throw s!"{ctx}: \"count\" must be at least 1"
  if to.isSome && count != 1 then throw s!"{ctx}: \"count\" other than 1 can't be used with \"to\" (list each person)"
  let amount ← match ← rMoney ctx j "amount" with
    | some a => pure a
    | none => throw s!"{ctx}: \"amount\" is required (per employee)"
  let date ← rDate ctx j "date" true
  let year := match (← rInt ctx j "year"), date with
    | some y, _ => y
    | none, some d => yearOf d
    | none, none => yr
  let cash ← rBool ctx j "cash" true
  let svc ← rStr ctx j "service" "general"
  unless ["general", "agricultural", "domestic"].contains svc do
    throw s!"{ctx}: \"service\" must be general, agricultural or domestic"
  let kind ← rStr ctx j "kind" "remuneration"
  unless ["remuneration", "disability_plan", "death_plan", "termination_death",
          "termination_disability", "survivor_payment"].contains kind do
    throw s!"{ctx}: unknown \"kind\" {kind}"
  let plan ← rBool ctx j "under_plan" true
  let anyway ← rBool ctx j "would_have_been_paid_anyway"
  let inBus ← rBool ctx j "in_course_of_trade_or_business" true
  let perf ← rStr ctx j "performed" "us"
  unless ["us", "abroad"].contains perf do throw s!"{ctx}: \"performed\" must be us or abroad"
  let citizen ← rBool ctx j "us_citizen"
  let amE ← rBool ctx j "american_employer"
  let cont ← rBool ctx j "in_contiguous_country_with_agreement"
  let alien ← rBool ctx j "alien_h_agricultural"
  let employerIs ← rStr ctx j "employer_is" "private"
  unless ["private", "us_government", "state_or_subdivision", "foreign_government",
          "international_organization", "school", "hospital", "nurses_training_school"].contains employerIs do
    throw s!"{ctx}: unknown \"employer_is\" {employerIs}"
  let employeeIs ← match fld j "employee_is" with
    | none => pure none
    | some (Json.str s) =>
      if ["ordinary", "enrolled_student", "spouse_of_enrolled_student", "patient", "student_nurse",
          "committed_to_penal_institution"].contains s then pure (some s)
      else throw s!"{ctx}: unknown \"employee_is\" {s}"
    | _ => throw s!"{ctx}: \"employee_is\" must be text"
  let from_ ← rDate ctx j "service_from" false
  let to_ ← rDate ctx j "service_to" true
  let surv ← rDate ctx j "survivor_of_employee_died" true
  pure { id := s!"p{i + 1}", to, count, amount, year, date, cash, svc, kind, plan, anyway, inBusiness := inBus,
         abroad := perf == "abroad", citizen, amEmployer := amE, contiguous := cont, alienH := alien,
         employerIs, employeeIs, from_, to_, survivorOf := surv }

def parseDay (yr : Int) (i : Nat) (j : Json) : Except String Day := do
  let ctx := s!"employed_days entry {i + 1}"
  checkKeys ctx ["date", "year", "individuals", "service", "days_in_different_weeks", "note"] j
  let date ← rDate ctx j "date" false
  let year := match (← rInt ctx j "year"), date with
    | some y, _ => y
    | none, some d => yearOf d
    | none, none => yr
  let ind := (← rInt ctx j "individuals").getD 1
  let svc ← rStr ctx j "service" "general"
  unless ["general", "agricultural", "domestic"].contains svc do
    throw s!"{ctx}: \"service\" must be general, agricultural or domestic"
  let n := (← rInt ctx j "days_in_different_weeks").getD 1
  if date.isNone && (fld j "days_in_different_weeks").isNone then
    throw s!"{ctx}: give a \"date\", or a \"year\" with \"days_in_different_weeks\""
  pure { date, year, ind, svc, n }

def topKeys : List String :=
  ["taxpayer", "year", "people", "relations", "marriages", "joint_return", "deduction", "itemized_deductions",
   "deductions_for_agi", "maintains_household", "spouse_itemizes", "spouse_absent_last_6_months",
   "payments", "employed_days", "note", "description", "question", "tax", "expected_tax"]

def parseCase (j : Json) : Except String Case := do
  checkKeys "the case" topKeys j
  let tp ← reqStr "the case" j "taxpayer"
  let year ← match ← rInt "the case" j "year" with
    | some y => pure y
    | none => throw "the case: \"year\" (the taxable year, a calendar year) is required"
  let startY := daysFromCivil year 1 1
  let closeY := daysFromCivil year 12 31
  let people ← match fld j "people" with
    | some (Json.arr a) => a.toList.mapM (parsePerson year startY closeY)
    | _ => throw "the case: \"people\" must be a list (include the taxpayer)"
  unless people.any (·.name == tp) do throw s!"the taxpayer {tp} must be listed in \"people\""
  let names := people.map (·.name)
  if names.eraseDups.length != names.length then throw "two people have the same name"
  let marriages ← match fld j "marriages" with
    | none => pure []
    | some (Json.arr a) => a.toList.mapM (parseMarriage people)
    | _ => throw "\"marriages\" must be a list"
  let relations ← parseRelations people tp j
  for p in people do
    for (z, _) in p.abodeWith do
      unless names.contains z do throw s!"person {p.name}: \"abode_with\" names {z}, who is not listed in \"people\""
      if z == tp then throw s!"person {p.name}: abode with the taxpayer {tp} goes in \"abode\", not \"abode_with\""
      if z == p.name then throw s!"person {p.name}: \"abode_with\" names the person himself"
  let ded ← rStr "the case" j "deduction" "standard"
  unless ["standard", "itemized"].contains ded do throw "\"deduction\" must be \"standard\" or \"itemized\""
  let pays ← match fld j "payments" with
    | none => pure []
    | some (Json.arr a) => (a.toList.zipIdx).mapM (fun (x, i) => parsePay year i x)
    | _ => throw "\"payments\" must be a list"
  let days ← match fld j "employed_days" with
    | none => pure []
    | some (Json.arr a) => (a.toList.zipIdx).mapM (fun (x, i) => parseDay year i x)
    | _ => throw "\"employed_days\" must be a list"
  pure { year, tp, people, marriages, relations,
         jointReq := ← rBool "the case" j "joint_return",
         itemize := ded == "itemized",
         itemized := (← rMoney "the case" j "itemized_deductions").getD 0,
         agiDed := (← rMoney "the case" j "deductions_for_agi").getD 0,
         maintains := ← rBool "the case" j "maintains_household",
         spouseItemizes := ← rBool "the case" j "spouse_itemizes",
         spouseAbsent6 := ← rBool "the case" j "spouse_absent_last_6_months",
         pays, days }

/-! ## Facts that depend only on dates and the case -/

/-- The moment at which the marriage to `s` is judged (§7703(a)(1)): the close of the year, or the
death of the spouse if the spouse died during the year. -/
def Case.determination (c : Case) (s : Person) : Int :=
  match s.died with
  | some d => if c.startY ≤ d ∧ d ≤ c.closeY then d else c.closeY
  | none => c.closeY

def Case.subsists (c : Case) (m : Marriage) (s : Person) : Bool :=
  let d := c.determination s
  m.date ≤ d && (m.ended.all (· > d)) && (s.died.all (· ≥ d))

def Case.separatedAt (c : Case) (m : Marriage) (s : Person) : Bool :=
  m.sep.any (· ≤ c.determination s)

def Marriage.partner (m : Marriage) (x : String) : Option String :=
  if m.a == x then some m.b else if m.b == x then some m.a else none

def Case.marriagesOf (c : Case) (x : String) : List (Marriage × Person) :=
  c.marriages.filterMap (fun m => (m.partner x).bind (fun n => (c.person? n).map (fun p => (m, p))))

/-- Has the person attained age `n` on or before the close of the year (or death)? -/
def Case.attained (c : Case) (p : Person) (n : Int) : Bool :=
  let cutoff := match p.died with
    | some d => min d c.closeY
    | none => c.closeY
  match p.born with
  | some b => addYears b n ≤ cutoff
  | none => (p.age.getD 0) ≥ n

def Case.ageAtClose (c : Case) (p : Person) : Option Int :=
  match p.born with
  | some b => some (c.year - yearOf b)
  | none => p.age

def Case.younger (c : Case) (p t : Person) : Bool :=
  match p.born, t.born with
  | some a, some b => a > b
  | _, _ =>
    match c.ageAtClose p, c.ageAtClose t with
    | some a, some b => a < b
    | _, _ => true   -- unknown: the person is assumed younger (see INPUT.md)

def Case.under (c : Case) (p : Person) (n : Int) (at_ : Int) : Bool :=
  match p.born with
  | some b => addYears b n > at_
  | none => (p.age.getD 1000) < n

def Case.nraIn (p : Person) (y : Int) : Bool := p.nra.contains y

def nm (s : String) : String := s
def yS (y : Int) : String := toString y

def Case.taxpayerP (c : Case) : Person := (c.person? c.tp).getD { name := c.tp }

def yearsSet (c : Case) : List Int := [c.year - 2, c.year - 1, c.year]

def periodsCover (ps : List (Int × Int)) (f t : Int) : Bool := ps.any (fun p => p.1 ≤ f && t ≤ p.2)

def payFacts (c : Case) (p : Pay) : List Fact :=
  let id := p.id
  let person := p.to.bind c.person?
  let tpP := c.taxpayerP
  let serviceDate := p.date.getD (daysFromCivil p.year 12 31)
  let spouseThen := match p.to with
    | some e => (c.marriagesOf c.tp).any (fun (m, s) => s.name == e && m.date ≤ daysFromCivil p.year 12 31 &&
        m.ended.all (· ≥ daysFromCivil p.year 1 1) && s.died.all (· ≥ daysFromCivil p.year 1 1))
    | none => false
  let under21 := match person with
    | some e => c.under e 21 serviceDate
    | none => false
  let penal := match p.employeeIs with
    | some s => s == "committed_to_penal_institution"
    | none =>
      match person with
      | some e =>
        let f := p.from_.getD (p.date.getD (daysFromCivil p.year 1 1))
        let t := p.to_.getD (p.date.getD (daysFromCivil p.year 12 31))
        periodsCover e.committed f t
      | none => false
  [fact "pay" [id], fact "pay_in_year" [id, yS p.year], fact "service_class" [id, p.svc]] ++
  (match p.to with | some n => [fact "pay_to" [id, n]] | none => []) ++
  when (p.employerIs != "private") (fact "employer_is" [id, p.employerIs]) ++
  (match p.employeeIs with
    | some s => when (s != "ordinary" && s != "committed_to_penal_institution") (fact "employee_is" [id, s])
    | none => []) ++
  when penal (fact "employee_is" [id, "committed_to_penal_institution"]) ++
  when (p.kind != "remuneration") (fact "pay_kind" [id, p.kind]) ++
  when p.plan (fact "under_employer_plan" [id]) ++
  when p.anyway (fact "would_have_been_paid_anyway" [id]) ++
  when (!p.cash) (fact "noncash" [id]) ++
  when (!p.inBusiness) (fact "outside_course_of_business" [id]) ++
  when (!p.abroad) (fact "performed_in_us" [id]) ++
  when (p.abroad && p.citizen && p.amEmployer) (fact "performed_abroad_by_citizen_for_american_employer" [id]) ++
  when p.contiguous (fact "contiguous_country_agreement" [id]) ++
  when p.alienH (fact "agricultural_alien_h" [id]) ++
  when spouseThen (fact "employee_was_spouse_of_taxpayer" [id]) ++
  when under21 (fact "employee_under_21" [id]) ++
  (match p.survivorOf with
    | some d => when (yearOf d < p.year) (fact "survivor_payment_after_death_year" [id])
    | none => [])

def relFacts (kind : String) (x z : String) : List Fact :=
  match kind with
  | "child" => [fact "child_of" [x, z]]
  | "parent" => [fact "child_of" [z, x]]
  | "stepchild" => [fact "stepchild_of" [x, z]]
  | "stepparent" => [fact "stepparent_of" [x, z]]
  | "sibling" => [fact "sibling_of" [x, z], fact "sibling_of" [z, x]]
  | "stepsibling" => [fact "stepsibling_of" [x, z], fact "stepsibling_of" [z, x]]
  | "nephew-niece" => [fact "nephew_or_niece_stated" [x, z]]
  | "aunt-uncle" => [fact "aunt_or_uncle_stated" [x, z]]
  | "in-law" => [fact "inlaw_of" [x, z], fact "inlaw_of" [z, x]]
  | "descendant" => [fact "descendant_stated" [x, z]]
  | "ancestor" => [fact "ancestor_stated" [x, z]]
  | _ => []

def rawFacts (c : Case) : List Fact :=
  let tp := c.tp
  let tpP := c.taxpayerP
  let y := c.year
  let others := c.people.filter (·.name != tp)
  let personFacts := c.people.flatMap (fun p =>
    let n := p.name
    [fact "person" [n]] ++
    when (n != tp) (fact "candidate" [n, tp]) ++
    when (n != tp && c.younger p tpP && (c.ageAtClose p).any (· < 25)) (fact "qc_age" [n, tp]) ++
    when (p.born.isNone && p.age.isNone) (fact "age_not_given" [n]) ++
    when (n != tp) (fact "other_person" [n]) ++
    p.abodeWith.flatMap (fun (z, half) =>
      match c.person? z with
      | some zP =>
        when half (fact "abode_over_half_with" [n, z]) ++
        when (half && c.younger p zP && (c.ageAtClose p).any (· < 25)) (fact "qc_age_of" [n, z])
      | none => []) ++
    when p.abodeHalf (fact "abode_over_half" [n]) ++
    when p.abodeAll (fact "abode_all_year" [n]) ++
    when p.sepHousehold (fact "separate_household_maintained" [n]) ++
    when (p.income == 0) (fact "no_income" [n]) ++
    when (p.gross == 0) (fact "no_gross_income" [n]) ++
    when p.jointReturn (fact "made_joint_return" [n]) ++
    when (p.jointReturn && !p.jointRefund) (fact "qc_joint_return_bar" [n]) ++
    when p.depOther (fact "dependent_of_another" [n]) ++
    when p.exemptOther (fact "exemption_allowable_to_another" [n]) ++
    when p.qcOther (fact "qualifying_child_of_other" [n]) ++
    when (Case.nraIn p y) (fact "nonresident_alien" [n]) ++
    when p.blind (fact "blind" [n]) ++
    when (c.attained p 65) (fact "attained_65" [n]))
  -- marriages: those of each person, judged at the right moment
  let marriedAtClose := c.people.flatMap (fun p =>
    let ms := c.marriagesOf p.name
    when (p.name != tp && ms.any (fun (m, s) => c.subsists m s && !c.separatedAt m s))
      (fact "married_at_close" [p.name]) ++
    when (p.name != tp && p.jointReturn && ms.any (fun (m, s) => c.subsists m s && !c.separatedAt m s))
      (fact "married_child_with_joint_return" [p.name]))
  let ms := c.marriagesOf tp
  let marriageFacts := ms.flatMap (fun (m, s) =>
    let sn := s.name
    let inForceAtDeath := match s.died with
      | some d => m.date ≤ d && m.ended.all (· > d)
      | none => false
    let diedYear := s.died.map yearOf
    let nraEither := Case.nraIn tpP y || Case.nraIn s y
    when (c.subsists m s) (fact "marriage_subsists" [tp, sn]) ++
    when (c.subsists m s && c.separatedAt m s) (fact "legally_separated" [tp, sn]) ++
    when (c.subsists m s && !(Case.nraIn s y)) (fact "spouse_not_nra" [tp, sn]) ++
    when (inForceAtDeath && diedYear == some y) (fact "spouse_died_in_year" [tp, sn]) ++
    when (inForceAtDeath && (diedYear == some (y - 1) || diedYear == some (y - 2)))
      (fact "spouse_died_preceding" [tp, sn]) ++
    (match s.died, diedYear with
     | some d, some dy =>
       when (inForceAtDeath && (dy == y - 1 || dy == y - 2) &&
             c.marriages.any (fun m2 => (m2.partner tp).any (· != sn) && m2.date > d && m2.date ≤ c.closeY))
         (fact "remarried_after" [tp, sn]) ++
       when (inForceAtDeath && !(Case.nraIn tpP dy) && !(Case.nraIn s dy))
         (fact "joint_return_possible" [tp, sn])
     | _, _ => []) ++
    when (m.date ≤ c.closeY && m.ended.all (· ≥ c.startY) && s.died.all (· ≥ c.startY))
      (fact "spouse_at_some_time" [sn]) ++
    when (c.jointReq && c.subsists m s && nraEither) (fact "nra_bars_joint_return" [tp]))
  let barred := ms.any (fun (m, s) => c.subsists m s && (Case.nraIn tpP y || Case.nraIn s y))
  let returnFacts :=
    when c.jointReq (fact "joint_return_requested" [tp]) ++
    when (!c.jointReq || barred) (fact "separate_return_filed" [tp]) ++
    when c.itemize (fact "itemizes" [tp]) ++
    when c.spouseItemizes (fact "spouse_itemizes" [tp]) ++
    when c.spouseAbsent6 (fact "spouse_absent_last_6_months" [tp]) ++
    when c.maintains (fact "maintains_household" [tp])
  -- relations; brothers and sisters by a shared parent
  let relF := c.relations.flatMap (fun (x, k, z) => relFacts k x z)
  let parentOf := c.relations.filterMap (fun (x, k, z) =>
    if k == "child" then some (x, z) else if k == "parent" then some (z, x) else none)
  let sharedParent := parentOf.flatMap (fun (x, p) => parentOf.filterMap (fun (x2, p2) =>
    if p == p2 && x != x2 then some (fact "sibling_of" [x, x2]) else none))
  let years := yearsSet c
  let yearFacts :=
    [fact "taxable_year" [yS y], fact "preceding_year" [yS (y - 1), yS y],
     fact "preceding_year" [yS (y - 2), yS (y - 1)]]
  let payF := (c.pays.filter (fun p => years.contains p.year)).flatMap (payFacts c)
  [fact "taxpayer" [tp]] ++ yearFacts ++ personFacts ++ marriedAtClose ++ marriageFacts ++ returnFacts ++
    relF ++ sharedParent ++ payF

/-! ## Wages: the $7,000 limit of §3306(b)(1), kept per employee and calendar year -/

def allocWages (pays : List Pay) (counted : String → Bool) : List (String × Int) :=
  let step := fun (st : List (String × Int) × List (String × Int)) (p : Pay) =>
    let (spent, out) := st
    if !(counted p.id) then (spent, out ++ [(p.id, (0 : Int))])
    else
      match p.to with
      | some nmE =>
        let key := s!"{nmE}|{p.year}"
        let sp := ((spent.find? (·.1 == key)).map (·.2)).getD 0
        let w := max 0 (min p.amount (usd 7000 - sp))
        (((key, sp + w) :: spent.filter (·.1 != key)), out ++ [(p.id, w)])
      | none =>
        let w := min p.amount (usd 7000)
        (spent, out ++ [(p.id, w * p.count)])
  (pays.foldl step ([], [])).2

def weeksOf (days : List Day) (svc : String) (minInd : Int) (z : Int) : Int :=
  let ds := days.filter (fun d => d.svc == svc && d.year == z && d.ind ≥ minInd)
  let dated := ((ds.filterMap (·.date)).map (fun x => (x + 4) / 7)).eraseDups
  dated.length + (ds.filter (·.date.isNone)).foldl (fun a d => a + d.n) 0


/-! ## Rules

Each rule is named after the subsection it comes from. They are grouped in stages (see the top of
the file); a rule only uses `neg` on predicates that `encode` supplies as given facts. -/

def r (name : String) (head : Atom) (body : List Atom) (neg : List Atom := []) : Rule :=
  { name, head, body, neg }

def tax (T : String := "T") : Atom := atom "taxpayer" [v T]

/-- Stage 1: kinship, qualifying children, the household the taxpayer maintains, and what is not
"employment" or not "wages" (all decided from given facts only). -/
def stage1Rules : List Rule := [
  -- kinship (§152(c)(2), §152(d)(2))
  r "§152(c)(2)(A): a child of Y is a descendant of Y" (atom "descendant_of" [v "X", v "Y"])
    [atom "child_of" [v "X", v "Y"]],
  r "§152(c)(2)(A): a descendant of a child of Z is a descendant of Z" (atom "descendant_of" [v "X", v "Z"])
    [atom "child_of" [v "X", v "Y"], atom "descendant_of" [v "Y", v "Z"]],
  r "§152(c)(2)(A): a descendant that the case states directly" (atom "descendant_of" [v "X", v "Y"])
    [atom "descendant_stated" [v "X", v "Y"]],
  r "§152(d)(2)(C): an ancestor of X is a person X descends from" (atom "ancestor_of" [v "A", v "X"])
    [atom "descendant_of" [v "X", v "A"]],
  r "§152(d)(2)(C): an ancestor that the case states directly" (atom "ancestor_of" [v "A", v "X"])
    [atom "ancestor_stated" [v "A", v "X"]],
  r "§152(d)(2)(F): a brother or sister of the father or mother" (atom "aunt_or_uncle_of" [v "X", v "T"])
    [atom "sibling_of" [v "X", v "P"], atom "child_of" [v "T", v "P"]],
  r "§152(d)(2)(F): an aunt or uncle that the case states directly" (atom "aunt_or_uncle_of" [v "X", v "T"])
    [atom "aunt_or_uncle_stated" [v "X", v "T"]],
  r "§152(d)(2)(E): a son or daughter of a brother or sister" (atom "nephew_or_niece_of" [v "X", v "T"])
    [atom "child_of" [v "X", v "S"], atom "sibling_of" [v "S", v "T"]],
  r "§152(d)(2)(E): a nephew or niece that the case states directly" (atom "nephew_or_niece_of" [v "X", v "T"])
    [atom "nephew_or_niece_stated" [v "X", v "T"]],
  -- §152(c)(2) relationship of a qualifying child (to any person Z of the case)
  r "§152(c)(2)(A): a child of Z or a descendant of such a child" (atom "qc_relationship_to" [v "P", v "Z"])
    [atom "descendant_of" [v "P", v "Z"]],
  r "§152(c)(2)(B): a brother or sister of Z" (atom "qc_relationship_to" [v "P", v "Z"])
    [atom "sibling_of" [v "P", v "Z"]],
  r "§152(c)(2)(B): a stepbrother or stepsister of Z" (atom "qc_relationship_to" [v "P", v "Z"])
    [atom "stepsibling_of" [v "P", v "Z"]],
  r "§152(c)(2)(B): a descendant of a brother or sister of Z" (atom "qc_relationship_to" [v "P", v "Z"])
    [atom "sibling_of" [v "S", v "Z"], atom "descendant_of" [v "P", v "S"]],
  r "§152(c)(2)(B): a descendant of a stepbrother or stepsister of Z" (atom "qc_relationship_to" [v "P", v "Z"])
    [atom "stepsibling_of" [v "S", v "Z"], atom "descendant_of" [v "P", v "S"]],
  r "§152(c)(2): relationship to the taxpayer" (atom "qc_relationship" [v "P", v "T"])
    [tax, atom "qc_relationship_to" [v "P", v "T"]],
  -- §152(c)(3): no birth date and no age given, so the age tests cannot fail
  r "§152(c)(3): neither a birth date nor an age is given, so the age requirements are taken to be met (INPUT.md, reading 6)"
    (atom "qc_age" [v "P", v "T"]) [atom "candidate" [v "P", v "T"], atom "age_not_given" [v "P"]],
  r "§152(c)(3): neither a birth date nor an age is given, so the age requirements are taken to be met (INPUT.md, reading 6)"
    (atom "qc_age_of" [v "P", v "Z"]) [atom "abode_over_half_with" [v "P", v "Z"], atom "age_not_given" [v "P"]],
  r "§152(c)(1): qualifying child (relationship, same abode over half the year, age, no joint return)"
    (atom "qualifying_child" [v "P", v "T"])
    [atom "qc_relationship" [v "P", v "T"], atom "abode_over_half" [v "P"], atom "qc_age" [v "P", v "T"]]
    [atom "qc_joint_return_bar" [v "P"]],
  -- §152(c)(1) for a taxpayer other than the one asked about (needed by §152(d)(1)(D), §151(d)(2), §152(b)(1))
  r "§152(c)(1): P is a qualifying child of Z, a taxpayer other than the taxpayer asked about (relationship, abode with Z over half the year, age, no joint return)"
    (atom "qc_of_other_pair" [v "P", v "Z"])
    [atom "qc_relationship_to" [v "P", v "Z"], atom "other_person" [v "Z"],
     atom "abode_over_half_with" [v "P", v "Z"], atom "qc_age_of" [v "P", v "Z"]]
    [atom "qc_joint_return_bar" [v "P"]],
  r "§152(d)(1)(D): P is a qualifying child of another taxpayer"
    (atom "qualifying_child_of_other" [v "P"]) [atom "qc_of_other_pair" [v "P", v "Z"]],
  r "§152(a)(1): a qualifying child of another taxpayer is that taxpayer's dependent"
    (atom "dependent_of_another" [v "P"]) [atom "qualifying_child_of_other" [v "P"]],
  r "§151(d)(2): a §151 deduction is allowable to another taxpayer for a dependent of that taxpayer"
    (atom "exemption_allowable_to_another" [v "P"]) [atom "dependent_of_another" [v "P"]],
  -- households the taxpayer maintains (§2(a)(1)(B), §2(b)(1))
  r "§2(b)(1)(A): a household the taxpayer maintains as his home is P's principal abode for over half the year"
    (atom "maintained_home_over_half" [v "P"])
    [tax, atom "maintains_household" [v "T"], atom "abode_over_half" [v "P"]],
  r "§2(a)(1)(B): a household the taxpayer maintains as his home is P's principal abode for the whole year"
    (atom "maintained_home_all_year" [v "P"])
    [tax, atom "maintains_household" [v "T"], atom "abode_all_year" [v "P"]],
  r "§2(b)(1)(B): the taxpayer maintains a household that is the parent's principal abode for the year"
    (atom "maintained_parent_home" [v "F"])
    [tax, atom "maintains_household" [v "T"], atom "abode_all_year" [v "F"]],
  r "§2(b)(1)(B): the taxpayer maintains a separate household that is the parent's principal abode"
    (atom "maintained_parent_home" [v "F"])
    [atom "separate_household_maintained" [v "F"]],
  -- §3306(c): service that is not employment
  r "§3306(c)(5)(A): service by an individual in the employ of his son or daughter"
    (atom "employment_excepted" [v "R"])
    [atom "pay_to" [v "R", v "E"], tax, atom "child_of" [v "T", v "E"]],
  r "§3306(c)(5)(A): service by an individual in the employ of his spouse"
    (atom "employment_excepted" [v "R"])
    [atom "employee_was_spouse_of_taxpayer" [v "R"]],
  r "§3306(c)(5)(B): service by a child under 21 in the employ of his father or mother"
    (atom "employment_excepted" [v "R"])
    [atom "pay_to" [v "R", v "E"], tax, atom "child_of" [v "E", v "T"], atom "employee_under_21" [v "R"]],
  r "§3306(c)(6): service in the employ of the United States Government"
    (atom "employment_excepted" [v "R"]) [atom "employer_is" [v "R", c "us_government"]],
  r "§3306(c)(7): service in the employ of a State or political subdivision"
    (atom "employment_excepted" [v "R"]) [atom "employer_is" [v "R", c "state_or_subdivision"]],
  r "§3306(c)(10)(A)(i): service for a school by an enrolled student attending classes"
    (atom "employment_excepted" [v "R"])
    [atom "employer_is" [v "R", c "school"], atom "employee_is" [v "R", c "enrolled_student"]],
  r "§3306(c)(10)(A)(ii): service for a school by the spouse of such a student"
    (atom "employment_excepted" [v "R"])
    [atom "employer_is" [v "R", c "school"], atom "employee_is" [v "R", c "spouse_of_enrolled_student"]],
  r "§3306(c)(10)(B): service for a hospital by a patient of the hospital"
    (atom "employment_excepted" [v "R"])
    [atom "employer_is" [v "R", c "hospital"], atom "employee_is" [v "R", c "patient"]],
  r "§3306(c)(11): service in the employ of a foreign government"
    (atom "employment_excepted" [v "R"]) [atom "employer_is" [v "R", c "foreign_government"]],
  r "§3306(c)(13): service as a student nurse for a hospital"
    (atom "employment_excepted" [v "R"])
    [atom "employer_is" [v "R", c "hospital"], atom "employee_is" [v "R", c "student_nurse"]],
  r "§3306(c)(13): service as a student nurse for a nurses' training school"
    (atom "employment_excepted" [v "R"])
    [atom "employer_is" [v "R", c "nurses_training_school"], atom "employee_is" [v "R", c "student_nurse"]],
  r "§3306(c)(16): service in the employ of an international organization"
    (atom "employment_excepted" [v "R"]) [atom "employer_is" [v "R", c "international_organization"]],
  r "§3306(c)(21): service performed by a person committed to a penal institution"
    (atom "employment_excepted" [v "R"])
    [atom "employee_is" [v "R", c "committed_to_penal_institution"]],
  -- §3306(c)(A),(B): where the service is performed
  r "§3306(c)(A): service performed within the United States"
    (atom "service_location_covered" [v "R"]) [atom "performed_in_us" [v "R"]],
  r "§3306(c)(B): service outside the United States by a citizen as employee of an American employer"
    (atom "service_location_covered" [v "R"])
    [atom "performed_abroad_by_citizen_for_american_employer" [v "R"]]
    [atom "contiguous_country_agreement" [v "R"]],
  -- §3306(b): remuneration that is not wages
  r "§3306(b)(2)(A): payment under an employer plan on account of sickness or accident disability"
    (atom "excluded_from_wages" [v "R"])
    [atom "pay_kind" [v "R", c "disability_plan"], atom "under_employer_plan" [v "R"]],
  r "§3306(b)(2)(C): payment under an employer plan on account of death"
    (atom "excluded_from_wages" [v "R"])
    [atom "pay_kind" [v "R", c "death_plan"], atom "under_employer_plan" [v "R"]],
  r "§3306(b)(7): remuneration other than in cash for service not in the course of the employer's trade or business"
    (atom "excluded_from_wages" [v "R"])
    [atom "noncash" [v "R"], atom "outside_course_of_business" [v "R"]],
  r "§3306(b)(10): payment under an employer plan upon termination because of death"
    (atom "excluded_from_wages" [v "R"])
    [atom "pay_kind" [v "R", c "termination_death"], atom "under_employer_plan" [v "R"]]
    [atom "would_have_been_paid_anyway" [v "R"]],
  r "§3306(b)(10): payment under an employer plan upon termination by retirement for disability"
    (atom "excluded_from_wages" [v "R"])
    [atom "pay_kind" [v "R", c "termination_disability"], atom "under_employer_plan" [v "R"]]
    [atom "would_have_been_paid_anyway" [v "R"]],
  r "§3306(b)(11): remuneration for agricultural labor paid in a medium other than cash"
    (atom "excluded_from_wages" [v "R"])
    [atom "noncash" [v "R"], atom "service_class" [v "R", c "agricultural"]],
  r "§3306(b)(15): payment to a survivor or the estate after the calendar year in which the employee died"
    (atom "excluded_from_wages" [v "R"])
    [atom "survivor_payment_after_death_year" [v "R"]]
]

/-- Stage 2: qualifying relatives, dependents, employment, wages, and marriage under §7703(a). -/
def stage2Rules : List Rule := [
  r "§3306(c)(1)(A)(i): $20,000 or more cash remuneration for agricultural labor in the calendar year"
    (atom "agricultural_employment_test_met" [v "Y"]) [atom "agricultural_cash_remuneration_20000" [v "Y"]],
  r "§3306(c)(1)(A)(i): $20,000 or more cash remuneration for agricultural labor in the preceding calendar year"
    (atom "agricultural_employment_test_met" [v "Y"])
    [atom "preceding_year" [v "P", v "Y"], atom "agricultural_cash_remuneration_20000" [v "P"]],
  r "§3306(c)(1)(A)(ii): 5 or more individuals in agricultural labor on each of 10 days in different weeks, this year"
    (atom "agricultural_employment_test_met" [v "Y"]) [atom "agricultural_five_individuals_ten_weeks" [v "Y"]],
  r "§3306(c)(1)(A)(ii): 5 or more individuals in agricultural labor on each of 10 days in different weeks, preceding year"
    (atom "agricultural_employment_test_met" [v "Y"])
    [atom "preceding_year" [v "P", v "Y"], atom "agricultural_five_individuals_ten_weeks" [v "P"]],
  r "§3306(c)(2): $1,000 or more cash remuneration for domestic service in the calendar year"
    (atom "domestic_employment_test_met" [v "Y"]) [atom "domestic_cash_remuneration_1000" [v "Y"]],
  r "§3306(c)(2): $1,000 or more cash remuneration for domestic service in the preceding calendar year"
    (atom "domestic_employment_test_met" [v "Y"])
    [atom "preceding_year" [v "P", v "Y"], atom "domestic_cash_remuneration_1000" [v "P"]],
  r "§3306(c): employment (general service, in the United States or abroad as described)"
    (atom "employment" [v "R"])
    [atom "service_class" [v "R", c "general"], atom "service_location_covered" [v "R"],
     atom "not_employment_excepted" [v "R"]],
  r "§3306(c)(1): agricultural labor is employment when the $20,000 or 10-day test is met (and not an H alien)"
    (atom "employment" [v "R"])
    [atom "service_class" [v "R", c "agricultural"], atom "service_location_covered" [v "R"],
     atom "not_employment_excepted" [v "R"], atom "pay_in_year" [v "R", v "Y"],
     atom "agricultural_employment_test_met" [v "Y"]]
    [atom "agricultural_alien_h" [v "R"]],
  r "§3306(c)(2): domestic service is employment when $1,000 or more cash is paid for it"
    (atom "employment" [v "R"])
    [atom "service_class" [v "R", c "domestic"], atom "service_location_covered" [v "R"],
     atom "not_employment_excepted" [v "R"], atom "pay_in_year" [v "R", v "Y"],
     atom "domestic_employment_test_met" [v "Y"]],
  r "§3306(b): wages are remuneration for employment, other than the excluded payments"
    (atom "wage_remuneration" [v "R"])
    [atom "employment" [v "R"], atom "not_excluded_from_wages" [v "R"]],
  -- §152(d)(2): relationship of a qualifying relative
  r "§152(d)(2)(A): a child or a descendant of a child" (atom "qr_kinship" [v "P", v "T"])
    [tax, atom "descendant_of" [v "P", v "T"]],
  r "§152(d)(2)(B): a brother or sister" (atom "qr_kinship" [v "P", v "T"])
    [tax, atom "sibling_of" [v "P", v "T"]],
  r "§152(d)(2)(B): a stepbrother or stepsister" (atom "qr_kinship" [v "P", v "T"])
    [tax, atom "stepsibling_of" [v "P", v "T"]],
  r "§152(d)(2)(C): the father or mother, or an ancestor of either" (atom "qr_kinship" [v "P", v "T"])
    [tax, atom "ancestor_of" [v "P", v "T"]],
  r "§152(d)(2)(D): a stepfather or stepmother" (atom "qr_kinship" [v "P", v "T"])
    [tax, atom "stepparent_of" [v "P", v "T"]],
  r "§152(d)(2)(E): a son or daughter of a brother or sister" (atom "qr_kinship" [v "P", v "T"])
    [tax, atom "nephew_or_niece_of" [v "P", v "T"]],
  r "§152(d)(2)(F): a brother or sister of the father or mother" (atom "qr_kinship" [v "P", v "T"])
    [tax, atom "aunt_or_uncle_of" [v "P", v "T"]],
  r "§152(d)(2)(G): a son-in-law, daughter-in-law, father-in-law, mother-in-law, brother-in-law or sister-in-law"
    (atom "qr_kinship" [v "P", v "T"]) [tax, atom "inlaw_of" [v "P", v "T"]],
  r "§152(d)(2)(H): a member of the taxpayer's household with the same principal abode, never his spouse that year"
    (atom "qr_household" [v "P", v "T"])
    [atom "candidate" [v "P", v "T"], atom "abode_all_year" [v "P"]]
    [atom "spouse_at_some_time" [v "P"]],
  r "§152(d)(1), (d)(2)(A)-(G): qualifying relative by kinship (no income, not a qualifying child of anyone)"
    (atom "qualifying_relative_by_kinship" [v "P", v "T"])
    [atom "qr_kinship" [v "P", v "T"], atom "no_income" [v "P"], atom "non_qualifying_child" [v "P", v "T"],
     atom "not_qualifying_child_of_other" [v "P"]],
  r "§152(d)(1), (d)(2)(A)-(G): qualifying relative"
    (atom "qualifying_relative" [v "P", v "T"])
    [atom "qualifying_relative_by_kinship" [v "P", v "T"]],
  r "§152(d)(1), (d)(2)(H): qualifying relative who is a household member"
    (atom "qualifying_relative" [v "P", v "T"])
    [atom "qr_household" [v "P", v "T"], atom "no_income" [v "P"], atom "non_qualifying_child" [v "P", v "T"],
     atom "not_qualifying_child_of_other" [v "P"]],
  -- §152(a), (b): dependents
  r "§152(a)(1): a qualifying child is a dependent (unless §152(b)(1) or (b)(2) applies)"
    (atom "dependent" [v "P", v "T"]) [atom "qualifying_child" [v "P", v "T"], atom "not_dependent_of_another" [v "T"]]
    [atom "made_joint_return" [v "P"]],
  r "§152(a)(2): a qualifying relative is a dependent (unless §152(b)(1) or (b)(2) applies)"
    (atom "dependent" [v "P", v "T"]) [atom "qualifying_relative" [v "P", v "T"], atom "not_dependent_of_another" [v "T"]]
    [atom "made_joint_return" [v "P"]],
  r "§152(a)(1): a dependent who is a qualifying child (not through §152(d)(2)(H))"
    (atom "dependent_other_than_household" [v "P", v "T"]) [atom "qualifying_child" [v "P", v "T"], atom "not_dependent_of_another" [v "T"]]
    [atom "made_joint_return" [v "P"]],
  r "§152(a)(2): a dependent who is a qualifying relative by kinship (not through §152(d)(2)(H))"
    (atom "dependent_other_than_household" [v "P", v "T"])
    [atom "qualifying_relative_by_kinship" [v "P", v "T"], atom "not_dependent_of_another" [v "T"]]
    [atom "made_joint_return" [v "P"]],
  r "§2(a)(1)(B)(i): a son, stepson, daughter or stepdaughter of the taxpayer (a child)"
    (atom "son_or_daughter_of" [v "C", v "T"]) [tax, atom "child_of" [v "C", v "T"]],
  r "§2(a)(1)(B)(i): a son, stepson, daughter or stepdaughter of the taxpayer (a stepchild)"
    (atom "son_or_daughter_of" [v "C", v "T"]) [tax, atom "stepchild_of" [v "C", v "T"]],
  -- §7703(a)
  r "§7703(a): married at the determination moment, and not legally separated under a decree"
    (atom "married_by_marriage" [v "T", v "S"])
    [tax, atom "marriage_subsists" [v "T", v "S"]] [atom "legally_separated" [v "T", v "S"]],
  r "§7703(a): the taxpayer is married"
    (atom "married_7703a" [v "T"]) [atom "married_by_marriage" [v "T", v "S"]]
]

/-- Stage 3: employer, surviving spouse, and the §7703(b) exception. -/
def employerRule (cls : String) (nameTxt : String) (pred : String) (prior : Bool) : Rule :=
  if prior then
    r s!"{nameTxt} in the preceding calendar year" (atom "employer_class" [v "T", c cls, v "Y"])
      [tax, atom "taxable_year" [v "Y"], atom "preceding_year" [v "P", v "Y"], atom pred [v "P"]]
  else
    r s!"{nameTxt} in the calendar year" (atom "employer_class" [v "T", c cls, v "Y"])
      [tax, atom "taxable_year" [v "Y"], atom pred [v "Y"]]

def stage3Rules : List Rule := [
  employerRule "general" "§3306(a)(1)(A): paid wages of $1,500 or more" "general_wages_1500" false,
  employerRule "general" "§3306(a)(1)(A): paid wages of $1,500 or more" "general_wages_1500" true,
  employerRule "general" "§3306(a)(1)(B): employed an individual on each of 10 days in different weeks" "employment_ten_weeks" false,
  employerRule "general" "§3306(a)(1)(B): employed an individual on each of 10 days in different weeks" "employment_ten_weeks" true,
  employerRule "agricultural" "§3306(a)(2)(A): paid wages of $20,000 or more for agricultural labor" "agricultural_wages_20000" false,
  employerRule "agricultural" "§3306(a)(2)(A): paid wages of $20,000 or more for agricultural labor" "agricultural_wages_20000" true,
  employerRule "agricultural" "§3306(a)(2)(B): employed 5 or more individuals in agricultural labor on each of 10 days in different weeks" "agricultural_five_individuals_ten_weeks" false,
  employerRule "agricultural" "§3306(a)(2)(B): employed 5 or more individuals in agricultural labor on each of 10 days in different weeks" "agricultural_five_individuals_ten_weeks" true,
  employerRule "domestic" "§3306(a)(3), (4): paid wages in cash of $1,000 or more for domestic service" "domestic_cash_wages_1000" false,
  employerRule "domestic" "§3306(a)(3), (4): paid wages in cash of $1,000 or more for domestic service" "domestic_cash_wages_1000" true,
  r "§2(a)(1), (2): surviving spouse (spouse died in either of the two preceding years, household with a dependent child, no remarriage, joint return possible)"
    (atom "surviving_spouse" [v "T"])
    [atom "spouse_died_preceding" [v "T", v "S"], atom "maintains_household" [v "T"],
     atom "son_or_daughter_of" [v "C", v "T"], atom "dependent" [v "C", v "T"],
     atom "maintained_home_all_year" [v "C"], atom "joint_return_possible" [v "T", v "S"]]
    [atom "remarried_after" [v "T", v "S"]],
  r "§7703(b): a married individual living apart who is treated as not married"
    (atom "considered_not_married_7703b" [v "T"])
    [atom "married_7703a" [v "T"], atom "separate_return_filed" [v "T"],
     atom "spouse_absent_last_6_months" [v "T"], atom "child_of" [v "C", v "T"],
     atom "dependent" [v "C", v "T"], atom "maintained_home_over_half" [v "C"]]
]

/-- Stage 4: marital status. -/
def stage4Rules : List Rule := [
  r "§7703(a), (b): the taxpayer is married to S (not legally separated, not treated as unmarried)"
    (atom "married_to" [v "T", v "S"])
    [atom "married_by_marriage" [v "T", v "S"], atom "not_considered_not_married_7703b" [v "T"]],
  r "§7703(a), (b); §1; §63(g); §68(b): the taxpayer is a married individual"
    (atom "married" [v "T"]) [atom "married_to" [v "T", v "S"]],
  r "§2(b)(1), (2)(B): married at the close of the year (spouse never a nonresident alien that year)"
    (atom "married_for_hoh" [v "T"])
    [atom "married_to" [v "T", v "S"], atom "spouse_not_nra" [v "T", v "S"]],
  r "§2(b)(2)(C): considered married at the close of the year because the spouse died during the year"
    (atom "married_for_hoh" [v "T"])
    [atom "spouse_died_in_year" [v "T", v "S"], atom "spouse_not_nra" [v "T", v "S"]]
    [atom "legally_separated" [v "T", v "S"]],
  r "§1(a)(1): a married individual who makes a single return jointly with his spouse"
    (atom "joint_return" [v "T"]) [atom "married" [v "T"]] [atom "separate_return_filed" [v "T"]],
  r "§1(d): a married individual who does not make a single return jointly with his spouse"
    (atom "married_filing_separately" [v "T"])
    [atom "married" [v "T"], atom "separate_return_filed" [v "T"]]
]

/-- Stage 5: head of household and personal exemptions. -/
def stage5Rules : List Rule := [
  r "§2(b)(1)(A)(i): maintains a home that is a qualifying child's abode for over half the year"
    (atom "household_for_hoh" [v "T"])
    [atom "qualifying_child" [v "C", v "T"], atom "maintained_home_over_half" [v "C"]]
    [atom "married_child_with_joint_return" [v "C"]],
  r "§2(b)(1)(A)(ii): maintains a home that is a dependent's abode for over half the year"
    (atom "household_for_hoh" [v "T"])
    [atom "dependent_other_than_household" [v "C", v "T"], atom "maintained_home_over_half" [v "C"]],
  r "§2(b)(1)(B): maintains a household that is the abode of a dependent father or mother"
    (atom "household_for_hoh" [v "T"])
    [atom "dependent_other_than_household" [v "F", v "T"], atom "child_of" [v "T", v "F"],
     atom "maintained_parent_home" [v "F"]],
  r "§2(b)(1): head of a household (not married, not a surviving spouse, maintains a qualifying household)"
    (atom "head_of_household" [v "T"])
    [atom "household_for_hoh" [v "T"], atom "not_married_for_hoh" [v "T"], atom "not_surviving_spouse" [v "T"]]
    [atom "nonresident_alien" [v "T"]],
  r "§151(b): an exemption for the taxpayer" (atom "exemption_for" [v "T", c "taxpayer"]) [tax],
  r "§151(b): an exemption for the spouse (no joint return, no gross income, not another's dependent)"
    (atom "exemption_for" [v "S", c "spouse"])
    [atom "married_to" [v "T", v "S"], atom "separate_return_filed" [v "T"], atom "no_gross_income" [v "S"],
     atom "not_dependent_of_another" [v "S"]],
  r "§151(a), (b): on a joint return the spouse is a taxpayer too, with his own exemption (the spouse exemption of §151(b) is for the separate return)"
    (atom "exemption_for" [v "S", c "joint_spouse"])
    [atom "joint_return" [v "T"], atom "married_to" [v "T", v "S"]],
  r "§151(c): on a joint return the spouse is a taxpayer too, so an exemption for each qualifying child of the spouse"
    (atom "exemption_for" [v "P", c "dependent"])
    [atom "joint_return" [v "T"], atom "married_to" [v "T", v "Z"], atom "qc_of_other_pair" [v "P", v "Z"]],
  r "§151(c): an exemption for each dependent" (atom "exemption_for" [v "P", c "dependent"])
    [atom "dependent" [v "P", v "T"]]
]

/-- Stage 6: the rate schedule, standard deduction, additional amounts and §68 applicable amount. -/
def stage6Rules : List Rule := [
  r "§1(a)(1): rates for married individuals filing jointly" (atom "rate_schedule" [v "T", c "1(a)"])
    [atom "joint_return" [v "T"]],
  r "§1(a)(2): rates for a surviving spouse" (atom "rate_schedule" [v "T", c "1(a)"])
    [atom "surviving_spouse" [v "T"]],
  r "§1(b): rates for a head of household" (atom "rate_schedule" [v "T", c "1(b)"])
    [atom "head_of_household" [v "T"]],
  r "§1(c): rates for an unmarried individual who is not a surviving spouse or head of household"
    (atom "rate_schedule" [v "T", c "1(c)"])
    [atom "not_married" [v "T"], atom "not_surviving_spouse" [v "T"], atom "not_head_of_household" [v "T"]],
  r "§1(d): rates for a married individual filing separately (not a head of household under §2(b)(2))"
    (atom "rate_schedule" [v "T", c "1(d)"])
    [atom "married_filing_separately" [v "T"], atom "not_head_of_household" [v "T"]],
  r "§63(c)(2)(A)(i): basic standard deduction for a joint return"
    (atom "basic_standard_deduction" [v "T", c "joint_or_surviving"]) [atom "joint_return" [v "T"]],
  r "§63(c)(2)(A)(ii): basic standard deduction for a surviving spouse"
    (atom "basic_standard_deduction" [v "T", c "joint_or_surviving"]) [atom "surviving_spouse" [v "T"]],
  r "§63(c)(2)(B): basic standard deduction for a head of household"
    (atom "basic_standard_deduction" [v "T", c "head_of_household"]) [atom "head_of_household" [v "T"]],
  r "§63(c)(2)(C): basic standard deduction in any other case"
    (atom "basic_standard_deduction" [v "T", c "other"])
    [atom "not_joint_return" [v "T"], atom "not_surviving_spouse" [v "T"], atom "not_head_of_household" [v "T"]],
  r "§63(c)(6)(A): married filing separately and the taxpayer itemizes"
    (atom "standard_deduction_zero" [v "T"])
    [atom "married_filing_separately" [v "T"], atom "not_head_of_household" [v "T"], atom "itemizes" [v "T"]],
  r "§63(c)(6)(A): married filing separately and the spouse itemizes"
    (atom "standard_deduction_zero" [v "T"])
    [atom "married_filing_separately" [v "T"], atom "not_head_of_household" [v "T"], atom "spouse_itemizes" [v "T"]],
  r "§63(c)(6)(B): a nonresident alien individual" (atom "standard_deduction_zero" [v "T"])
    [tax, atom "nonresident_alien" [v "T"]],
  r "§63(f)(1)(A): the taxpayer has attained age 65" (atom "additional_amount" [v "T", c "taxpayer_aged"])
    [tax, atom "attained_65" [v "T"]],
  r "§63(f)(1)(B): the spouse has attained age 65 and an exemption for the spouse is allowable"
    (atom "additional_amount" [v "T", c "spouse_aged"])
    [tax, atom "exemption_for" [v "S", c "spouse"], atom "attained_65" [v "S"]],
  r "§63(f)(1)(A): on a joint return the spouse is a taxpayer too, and has attained age 65"
    (atom "additional_amount" [v "T", c "joint_spouse_aged"])
    [atom "joint_return" [v "T"], atom "married_to" [v "T", v "S"], atom "attained_65" [v "S"]],
  r "§63(f)(2)(A): the taxpayer is blind" (atom "additional_amount" [v "T", c "taxpayer_blind"])
    [tax, atom "blind" [v "T"]],
  r "§63(f)(2)(B): the spouse is blind and an exemption for the spouse is allowable"
    (atom "additional_amount" [v "T", c "spouse_blind"])
    [tax, atom "exemption_for" [v "S", c "spouse"], atom "blind" [v "S"]],
  r "§63(f)(2)(A): on a joint return the spouse is a taxpayer too, and is blind"
    (atom "additional_amount" [v "T", c "joint_spouse_blind"])
    [atom "joint_return" [v "T"], atom "married_to" [v "T", v "S"], atom "blind" [v "S"]],
  r "§63(f)(3): higher additional amount ($750) for an individual not married and not a surviving spouse"
    (atom "higher_additional_amount" [v "T"])
    [atom "not_married" [v "T"], atom "not_surviving_spouse" [v "T"]],
  r "§68(b)(1)(A): applicable amount $300,000 for a joint return" (atom "applicable_amount_68b" [v "T", c "A"])
    [atom "joint_return" [v "T"]],
  r "§68(b)(1)(A): applicable amount $300,000 for a surviving spouse" (atom "applicable_amount_68b" [v "T", c "A"])
    [atom "surviving_spouse" [v "T"]],
  r "§68(b)(1)(B): applicable amount $275,000 for a head of household" (atom "applicable_amount_68b" [v "T", c "B"])
    [atom "head_of_household" [v "T"]],
  r "§68(b)(1)(C): applicable amount $250,000 for an unmarried individual (not surviving spouse or head of household)"
    (atom "applicable_amount_68b" [v "T", c "C"])
    [atom "not_married" [v "T"], atom "not_surviving_spouse" [v "T"], atom "not_head_of_household" [v "T"]],
  r "§68(b)(1)(D): applicable amount $150,000 for a married individual filing separately"
    (atom "applicable_amount_68b" [v "T", c "D"])
    [atom "married_filing_separately" [v "T"], atom "not_head_of_household" [v "T"]]
]

/-! ## Stages: after a stage, add what it did not decide as given facts -/

structure Compl where
  pred : String
  dom : String
  new : String

structure Stage where
  rules : List Rule
  extra : Case → List Fact → Except String (List Fact) := fun _ _ => pure []
  compl : List Compl := []

def hasF (db : List Fact) (p : String) (a : List String) : Bool := db.any (fun f => f.pred == p && f.args == a)

def complements (db : List Fact) (cs : List Compl) : List Fact :=
  cs.flatMap (fun cp => (db.filter (·.pred == cp.dom)).filterMap (fun d =>
    if hasF db cp.pred d.args then none else some { pred := cp.new, args := d.args }))

/-- After stage 1: thresholds that count remuneration paid (before the $7,000 limit). -/
def extra1 (cs : Case) (db : List Fact) : Except String (List Fact) :=
  pure <| (yearsSet cs).flatMap fun z =>
    let ps := cs.pays.filter (fun p => p.year == z && !(hasF db "employment_excepted" [p.id]))
    let sum := fun (svc : String) =>
      (ps.filter (fun p => p.svc == svc && p.cash)).foldl (fun a p => a + p.count * p.amount) 0
    when (sum "agricultural" ≥ usd 20000) (fact "agricultural_cash_remuneration_20000" [yS z]) ++
    when (weeksOf cs.days "agricultural" 5 z ≥ 10) (fact "agricultural_five_individuals_ten_weeks" [yS z]) ++
    when (sum "domestic" ≥ usd 1000) (fact "domestic_cash_remuneration_1000" [yS z])

def wageOf (w : List (String × Int)) (p : Pay) : Int := ((w.find? (·.1 == p.id)).map (·.2)).getD 0

/-- After stage 2: thresholds that count wages (after the $7,000 limit) and days. -/
def extra2 (cs : Case) (db : List Fact) : Except String (List Fact) :=
  let relevant := cs.pays.filter (fun p => (yearsSet cs).contains p.year)
  let w := allocWages relevant (fun id => hasF db "wage_remuneration" [id])
  pure <| [cs.year - 1, cs.year].flatMap fun z =>
    let ps := relevant.filter (·.year == z)
    let tot := fun (svc : String) (cashOnly : Bool) =>
      (ps.filter (fun p => p.svc == svc && (!cashOnly || p.cash))).foldl (fun a p => a + wageOf w p) 0
    when (tot "general" false ≥ usd 1500) (fact "general_wages_1500" [yS z]) ++
    when (tot "agricultural" false ≥ usd 20000) (fact "agricultural_wages_20000" [yS z]) ++
    when (tot "domestic" true ≥ usd 1000) (fact "domestic_cash_wages_1000" [yS z]) ++
    when (weeksOf cs.days "general" 1 z ≥ 10) (fact "employment_ten_weeks" [yS z])

def stages : List Stage := [
  { rules := stage1Rules, extra := extra1,
    compl := [⟨"qualifying_child", "candidate", "non_qualifying_child"⟩,
              ⟨"qualifying_child_of_other", "person", "not_qualifying_child_of_other"⟩,
              ⟨"dependent_of_another", "person", "not_dependent_of_another"⟩,
              ⟨"employment_excepted", "pay", "not_employment_excepted"⟩,
              ⟨"excluded_from_wages", "pay", "not_excluded_from_wages"⟩] },
  { rules := stage2Rules, extra := extra2 },
  { rules := stage3Rules,
    compl := [⟨"surviving_spouse", "taxpayer", "not_surviving_spouse"⟩,
              ⟨"considered_not_married_7703b", "taxpayer", "not_considered_not_married_7703b"⟩] },
  { rules := stage4Rules,
    compl := [⟨"married", "taxpayer", "not_married"⟩,
              ⟨"joint_return", "taxpayer", "not_joint_return"⟩,
              ⟨"married_for_hoh", "taxpayer", "not_married_for_hoh"⟩] },
  { rules := stage5Rules,
    compl := [⟨"head_of_household", "taxpayer", "not_head_of_household"⟩] },
  { rules := stage6Rules }
]

def allRules : List Rule := stages.flatMap (·.rules)

def encodeCase (cs : Case) : Except String (List Fact) := do
  let mut facts := rawFacts cs
  let mut rs : List Rule := []
  for s in stages do
    rs := rs ++ s.rules
    let db := (saturate facts rs).db.map (·.1)
    let ex ← s.extra cs db
    facts := facts ++ complements db s.compl ++ ex
  pure facts


/-! ## Sentences for the why trees -/

def templates : Templates := [
  ("taxpayer", "$1 is the taxpayer"),
  ("taxable_year", "the taxable year is the calendar year $1"),
  ("preceding_year", "$1 is the calendar year before $2"),
  ("person", "$1 is a person in the case"),
  ("candidate", "$1 is a person other than the taxpayer $2"),
  ("child_of", "$1 is a child (son or daughter) of $2"),
  ("stepchild_of", "$1 is a stepson or stepdaughter of $2"),
  ("sibling_of", "$1 is a brother or sister of $2"),
  ("stepsibling_of", "$1 is a stepbrother or stepsister of $2"),
  ("stepparent_of", "$1 is a stepfather or stepmother of $2"),
  ("inlaw_of", "$1 is a son-, daughter-, father-, mother-, brother- or sister-in-law of $2"),
  ("descendant_stated", "the case says $1 is a descendant of $2"),
  ("ancestor_stated", "the case says $1 is an ancestor of $2"),
  ("nephew_or_niece_stated", "the case says $1 is a son or daughter of a brother or sister of $2"),
  ("aunt_or_uncle_stated", "the case says $1 is a brother or sister of a parent of $2"),
  ("descendant_of", "$1 is a descendant of $2"),
  ("ancestor_of", "$1 is an ancestor of $2"),
  ("aunt_or_uncle_of", "$1 is a brother or sister of a parent of $2"),
  ("nephew_or_niece_of", "$1 is a son or daughter of a brother or sister of $2"),
  ("abode_over_half", "$1 has the same principal place of abode as the taxpayer for more than half of the taxable year"),
  ("abode_all_year", "$1 has the same principal place of abode as the taxpayer for the whole taxable year"),
  ("separate_household_maintained", "the taxpayer maintains a household that is $1's principal place of abode for the whole taxable year"),
  ("maintains_household", "$1 furnishes over half of the cost of maintaining the household that is his or her home"),
  ("qc_age", "$1 is younger than $2 and less than 25 years old at the end of the taxable year"),
  ("qc_age_of", "$1 is younger than $2 and less than 25 years old at the end of the taxable year"),
  ("age_not_given", "neither a birth date nor an age is given for $1"),
  ("other_person", "$1 is a person other than the taxpayer"),
  ("abode_over_half_with", "$1 has the same principal place of abode as $2 for more than half of the taxable year"),
  ("qc_relationship_to", "$1 is a child, brother, sister, stepbrother or stepsister of $2, or a descendant of one"),
  ("qc_of_other_pair", "$1 is a qualifying child of $2, a taxpayer other than the one asked about"),
  ("not_qualifying_child_of_other", "$1 is not a qualifying child of a taxpayer other than the taxpayer"),
  ("not_dependent_of_another", "$1 is not a dependent of another taxpayer"),
  ("no_income", "$1 has no income for the calendar year"),
  ("no_gross_income", "$1 has no gross income for the calendar year"),
  ("made_joint_return", "$1 made a joint return with a spouse"),
  ("qc_joint_return_bar", "$1 filed a joint return with a spouse (other than only to claim a refund)"),
  ("dependent_of_another", "$1 is a dependent of another taxpayer"),
  ("exemption_allowable_to_another", "a deduction under §151 is allowable to another taxpayer for $1"),
  ("qualifying_child_of_other", "$1 is a qualifying child of a taxpayer other than the taxpayer"),
  ("nonresident_alien", "$1 is a nonresident alien at some time during the taxable year"),
  ("blind", "$1 is blind (at the close of the year, or at death)"),
  ("attained_65", "$1 has attained age 65 before the close of the taxable year"),
  ("married_at_close", "$1 is married at the close of the year"),
  ("married_child_with_joint_return", "$1 is married at the close of the year and made a joint return"),
  ("marriage_subsists", "the taxpayer $1 and $2 are married at the moment their marriage is judged (§7703(a)(1))"),
  ("legally_separated", "$1 and $2 are legally separated under a decree"),
  ("spouse_not_nra", "$2, the spouse of $1, is not a nonresident alien at any time in the taxable year"),
  ("spouse_died_in_year", "the spouse $2 of $1 died during the taxable year"),
  ("spouse_died_preceding", "the spouse $2 of $1 died during one of the two years before the taxable year"),
  ("remarried_after", "$1 has remarried after the death of $2, before the close of the taxable year"),
  ("joint_return_possible", "a joint return of $1 and $2 could have been made for the year of the death"),
  ("spouse_at_some_time", "$1 was the taxpayer's spouse at some time in the taxable year (without regard to §7703)"),
  ("nra_bars_joint_return", "no joint return can be made by $1 because a spouse is a nonresident alien"),
  ("joint_return_requested", "$1 and the spouse want to make a single return jointly"),
  ("separate_return_filed", "$1 does not make a single return jointly with a spouse"),
  ("itemizes", "$1 elects to itemize deductions"),
  ("spouse_itemizes", "the spouse of $1 itemizes deductions on a separate return"),
  ("spouse_absent_last_6_months", "during the last 6 months of the year the spouse of $1 is not a member of the household"),
  ("qc_relationship", "$1 is a child, brother, sister, stepbrother or stepsister of $2, or a descendant of one"),
  ("qualifying_child", "$1 is a qualifying child of $2"),
  ("non_qualifying_child", "$1 is not a qualifying child of $2"),
  ("maintained_home_over_half", "the taxpayer maintains as his home the household that is $1's principal abode for over half the year"),
  ("maintained_home_all_year", "the taxpayer maintains as his home the household that is $1's principal abode for the whole year"),
  ("maintained_parent_home", "the taxpayer maintains a household that is the principal abode of the parent $1 for the year"),
  ("qr_kinship", "$1 is related to $2 as described in §152(d)(2)(A)-(G)"),
  ("qr_household", "$1 is a member of $2's household with the same principal abode (§152(d)(2)(H))"),
  ("qualifying_relative_by_kinship", "$1 is a qualifying relative of $2 by kinship"),
  ("qualifying_relative", "$1 is a qualifying relative of $2"),
  ("dependent", "$1 is a dependent of $2"),
  ("dependent_other_than_household", "$1 is a dependent of $2 other than only by §152(d)(2)(H)"),
  ("son_or_daughter_of", "$1 is a son, stepson, daughter or stepdaughter of $2"),
  ("married_by_marriage", "$1 is married to $2 under §7703(a)"),
  ("married_7703a", "$1 is married under §7703(a)"),
  ("considered_not_married_7703b", "$1 is considered not married under §7703(b)"),
  ("not_considered_not_married_7703b", "$1 is not considered unmarried under §7703(b)"),
  ("married_to", "$1 is married to $2"),
  ("married", "$1 is a married individual"),
  ("not_married", "$1 is not a married individual"),
  ("married_for_hoh", "$1 is married at the close of the taxable year (§2(b))"),
  ("not_married_for_hoh", "$1 is not married at the close of the taxable year (§2(b))"),
  ("joint_return", "$1 makes a single return jointly with the spouse"),
  ("not_joint_return", "$1 does not make a joint return"),
  ("married_filing_separately", "$1 is a married individual who does not make a joint return"),
  ("surviving_spouse", "$1 is a surviving spouse"),
  ("not_surviving_spouse", "$1 is not a surviving spouse"),
  ("household_for_hoh", "$1 maintains a household of the kind described in §2(b)(1)(A) or (B)"),
  ("head_of_household", "$1 is the head of a household"),
  ("not_head_of_household", "$1 is not the head of a household"),
  ("exemption_for", "an exemption is allowed for $1 as the $2"),
  ("rate_schedule", "$1's tax is determined under §$2"),
  ("basic_standard_deduction", "$1's basic standard deduction is the one for: $2"),
  ("standard_deduction_zero", "$1's standard deduction is zero"),
  ("additional_amount", "$1 is entitled to an additional standard deduction amount: $2"),
  ("higher_additional_amount", "$1's additional amounts are 750 dollars instead of 600"),
  ("applicable_amount_68b", "$1's §68(b) applicable amount is that of subparagraph ($2)"),
  ("pay", "$1 is a remuneration entry of the case"),
  ("pay_in_year", "$1 was paid in calendar year $2"),
  ("service_class", "$1 is for $2 service"),
  ("pay_to", "$1 was paid to $2"),
  ("employer_is", "the employer for $1 is: $2"),
  ("employee_is", "the employee for $1 is: $2"),
  ("pay_kind", "$1 is a $2 payment"),
  ("under_employer_plan", "$1 is paid under a plan of the employer"),
  ("would_have_been_paid_anyway", "$1 would have been paid had the employment not ended"),
  ("noncash", "$1 is paid in a medium other than cash"),
  ("outside_course_of_business", "$1 is for service not in the course of the employer's trade or business"),
  ("performed_in_us", "the service for $1 was performed within the United States"),
  ("performed_abroad_by_citizen_for_american_employer", "the service for $1 was performed outside the United States by a citizen as employee of an American employer"),
  ("contiguous_country_agreement", "the service for $1 was in a contiguous country with an unemployment compensation agreement"),
  ("agricultural_alien_h", "the agricultural labor for $1 was by an alien admitted under INA §§214(c) and 101(a)(15)(H)"),
  ("employee_was_spouse_of_taxpayer", "the employee for $1 was the taxpayer's spouse"),
  ("employee_under_21", "the employee for $1 was under 21"),
  ("survivor_payment_after_death_year", "$1 is paid to a survivor or estate after the calendar year the employee died"),
  ("employment_excepted", "the service for $1 is excepted from employment"),
  ("not_employment_excepted", "the service for $1 is not excepted from employment"),
  ("excluded_from_wages", "$1 is excluded from wages"),
  ("not_excluded_from_wages", "$1 is not excluded from wages"),
  ("service_location_covered", "the place where the service for $1 was performed is covered"),
  ("agricultural_cash_remuneration_20000", "cash remuneration of 20,000 dollars or more for agricultural labor was paid in $1"),
  ("agricultural_five_individuals_ten_weeks", "in $1, 5 or more individuals were employed in agricultural labor on each of 10 days in different weeks"),
  ("domestic_cash_remuneration_1000", "cash remuneration of 1,000 dollars or more for domestic service was paid in $1"),
  ("agricultural_employment_test_met", "the agricultural-labor test of §3306(c)(1)(A) is met for $1"),
  ("domestic_employment_test_met", "the domestic-service test of §3306(c)(2) is met for $1"),
  ("employment", "the service for $1 is employment"),
  ("wage_remuneration", "$1 is wages"),
  ("general_wages_1500", "wages of 1,500 dollars or more (other than domestic and agricultural) were paid in $1"),
  ("agricultural_wages_20000", "wages of 20,000 dollars or more for agricultural labor were paid in $1"),
  ("domestic_cash_wages_1000", "wages in cash of 1,000 dollars or more for domestic service were paid in $1"),
  ("employment_ten_weeks", "an individual was employed on each of 10 days in different weeks of $1"),
  ("employer_class", "$1 is an employer for $2 service in calendar year $3")
]

/-! ## The arithmetic -/

/-- (upper bound in dollars or -1, base, rate in tenths of a percent, lower bound in dollars) -/
def schedule (s : String) : List (Int × Int × Int × Int) :=
  match s with
  | "1(a)" => [(36900, 0, 150, 0), (89150, usd 5535, 280, 36900), (140000, usd 20165, 310, 89150),
               (250000, usd 35928 + M / 2, 360, 140000), (-1, usd 75528 + M / 2, 396, 250000)]
  | "1(b)" => [(29600, 0, 150, 0), (76400, usd 4440, 280, 29600), (127500, usd 17544, 310, 76400),
               (250000, usd 33385, 360, 127500), (-1, usd 77485, 396, 250000)]
  | "1(c)" => [(22100, 0, 150, 0), (53500, usd 3315, 280, 22100), (115000, usd 12107, 310, 53500),
               (250000, usd 31172, 360, 115000), (-1, usd 79772, 396, 250000)]
  | "1(d)" => [(18450, 0, 150, 0), (44575, usd 2767 + M / 2, 280, 18450), (70000, usd 10082 + M / 2, 310, 44575),
               (125000, usd 17964 + M / 4, 360, 70000), (-1, usd 37764 + M / 4, 396, 125000)]
  | _ => []

def rateStr (r : Int) : String :=
  if r % 10 == 0 then s!"{r / 10}%" else s!"{r / 10}.{r % 10}%"

def bracketTax (s : String) (ti : Int) : Except String (Int × String) :=
  match (schedule s).find? (fun b => b.1 == -1 || ti ≤ usd b.1) with
  | some (_, base, rate, lower) =>
    let tax := base + (ti - usd lower) * rate / 1000
    let line :=
      if lower == 0 then s!"§{s}: tax on taxable income {fmt ti} = {rateStr rate} × {fmt ti} = {fmt tax}"
      else s!"§{s}: tax on taxable income {fmt ti} (over {fmt (usd lower)}) = {fmt base} + {rateStr rate} × ({fmt ti} − {fmt (usd lower)}) = {fmt tax}"
    pure (tax, line)
  | none => throw s!"no rate schedule §{s}"

def ceilDiv (a b : Int) : Int := (a + b - 1) / b

def amountOf (cls : String) : Int :=
  match cls with
  | "A" => usd 300000
  | "B" => usd 275000
  | "C" => usd 250000
  | _ => usd 150000

def statusWord (decided : List Fact) (tp : String) : String :=
  let names := [("joint_return", "married individual making a joint return (§1(a)(1))"),
    ("surviving_spouse", "surviving spouse (§2(a))"), ("head_of_household", "head of a household (§2(b))"),
    ("married_filing_separately", "married individual not making a joint return (§1(d))")]
  let hits := names.filter (fun (p, _) => hasF decided p [tp] && !(p == "married_filing_separately" && hasF decided "head_of_household" [tp]))
  match hits with
  | [] => "unmarried individual (§1(c))"
  | _ => " and ".intercalate (hits.map (·.2))

def amount (j : Json) (decided : List Fact) : Except String (Int × List String) := do
  let cs ← parseCase j
  let tp := cs.tp
  let y := cs.year
  let tpP := cs.taxpayerP
  let has := fun (p : String) (a : List String) => hasF decided p a
  let mut tr : List String := []
  tr := tr ++ [s!"Taxpayer {tp}, taxable year {y}: {statusWord decided tp}"]
  -- §1: which rate schedule
  let sch := ((decided.filter (fun f => f.pred == "rate_schedule" && f.args.head? == some tp)).filterMap
    (fun f => f.args[1]?)).eraseDups
  let sched ← match sch with
    | [s] => pure s
    | [] => throw "no rate schedule of §1 applies"
    | _ => throw s!"conflicting rate schedules {sch}"
  -- gross income and adjusted gross income (§63(b), joint return adds the spouse)
  let spouses := (decided.filter (fun f => f.pred == "married_to" && f.args.head? == some tp)).filterMap
    (fun f => f.args[1]? >>= cs.person?)
  let joint := has "joint_return" [tp]
  let spouseGross := if joint then spouses.foldl (fun a s => a + s.gross) 0 else 0
  let gross := tpP.gross + spouseGross
  let agi := gross - cs.agiDed
  tr := tr ++ [s!"§63(a), (b): gross income {fmt gross}" ++
    (if joint && spouseGross != 0 then s!" ({fmt tpP.gross} + {fmt spouseGross} for the spouse, joint return)" else "") ++
    s!" − deductions in arriving at adjusted gross income {fmt cs.agiDed} = adjusted gross income {fmt agi}"]
  let special := 2018 ≤ y ∧ y ≤ 2025
  -- §68(b) applicable amount
  let cls := ((decided.filter (fun f => f.pred == "applicable_amount_68b" && f.args.head? == some tp)).filterMap
    (fun f => f.args[1]?)).head?.getD "C"
  let applicable := amountOf cls
  let excess := max 0 (agi - applicable)
  -- deductions
  let mut deduction : Int := 0
  if cs.itemize then
    let mut item := cs.itemized
    if special then
      tr := tr ++ [s!"§63(d), (a): itemized deductions {fmt item}; §68(f): §68 does not apply to a year in 2018-2025"]
    else
      let red := min (excess * 3 / 100) (item * 80 / 100)
      tr := tr ++ [s!"§68(a), (b)(1)({cls}): applicable amount {fmt applicable}; excess of AGI {fmt excess}; reduction = lesser of 3% × {fmt excess} = {fmt (excess * 3 / 100)} and 80% × {fmt item} = {fmt (item * 80 / 100)} → {fmt red}"]
      item := item - red
      tr := tr ++ [s!"§63(d): itemized deductions after the §68 reduction = {fmt item}"]
    deduction := item
  else
    let cat := ((decided.filter (fun f => f.pred == "basic_standard_deduction" && f.args.head? == some tp)).filterMap
      (fun f => f.args[1]?)).head?.getD "other"
    let baseC := if special then usd 12000 else usd 3000
    let baseB := if special then usd 18000 else usd 4400
    let basic0 := if cat == "joint_or_surviving" then 2 * baseC else if cat == "head_of_household" then baseB else baseC
    let why := if cat == "joint_or_surviving" then s!"§63(c)(2)(A): 200% of {fmt baseC}"
      else if cat == "head_of_household" then s!"§63(c)(2)(B): {fmt baseB}" else s!"§63(c)(2)(C): {fmt baseC}"
    tr := tr ++ [s!"{why}{if special then " (§63(c)(7), years 2018-2025)" else ""} = basic standard deduction {fmt basic0}"]
    let mut basic := basic0
    if has "exemption_allowable_to_another" [tp] then
      let cap := max (usd 500) (usd 250 + tpP.earned)
      basic := min basic cap
      tr := tr ++ [s!"§63(c)(5): a §151 deduction is allowable to another taxpayer, so the basic standard deduction is at most the greater of $500 and $250 + earned income {fmt tpP.earned} = {fmt cap}: {fmt basic}"]
    let n := ((decided.filter (fun f => f.pred == "additional_amount" && f.args.head? == some tp)).length : Int)
    let unit := if has "higher_additional_amount" [tp] then usd 750 else usd 600
    let add := n * unit
    if n > 0 then
      tr := tr ++ [s!"§63(c)(3), (f): {n} additional amount(s) × {fmt unit} = {fmt add}"]
    if has "standard_deduction_zero" [tp] then
      tr := tr ++ [s!"§63(c)(6): the standard deduction is zero"]
      deduction := 0
    else
      deduction := basic + add
      tr := tr ++ [s!"§63(c)(1): standard deduction = basic {fmt basic} + additional {fmt add} = {fmt deduction}"]
  -- §151 exemptions
  let exemps := (decided.filter (fun f => f.pred == "exemption_for")).map (fun f => (f.args.head?.getD "", f.args.getD 1 ""))
  let baseEx := if special then 0 else usd 2000
  let step := if cls == "D" then usd 1250 else usd 2500
  let pct := if excess > 0 && !special then min 100 (2 * ceilDiv excess step) else 0
  let perEx := baseEx * (100 - pct) / 100
  let mut exTotal : Int := 0
  for (who, basis) in exemps do
    let own := basis == "taxpayer" || basis == "joint_spouse"
    let amt := if own && has "exemption_allowable_to_another" [who] then 0 else perEx
    exTotal := exTotal + amt
    let basisTxt := if basis == "joint_spouse" then "spouse, a taxpayer too on the joint return" else basis
    tr := tr ++ [s!"§151({if basis == "dependent" then "c" else "b"}): exemption for {who} ({basisTxt}){if own && amt == 0 && perEx != 0 then " — a §151 deduction is allowable to another taxpayer for him, so §151(d)(2) makes the amount zero" else ""} = {fmt amt}"]
  tr := tr ++ [s!"§151(d): exemption amount {fmt baseEx}" ++
    (if special then " (§151(d)(5): zero for years 2018-2025)" else "") ++
    (if pct > 0 then s!"; AGI exceeds the §68(b) amount {fmt applicable} by {fmt excess}, so §151(d)(3) reduces it by {pct}% to {fmt perEx}" else "") ++
    s!"; total exemptions = {fmt exTotal}"]
  let ti := max 0 (agi - deduction - exTotal)
  tr := tr ++ [s!"§63: taxable income = max 0 ({fmt agi} − {fmt deduction} − {fmt exTotal}) = {fmt ti}"]
  let (incomeTax, line) ← bracketTax sched ti
  tr := tr ++ [line]
  -- §3301: excise tax on wages
  let relevant := cs.pays.filter (fun p => (yearsSet cs).contains p.year)
  let w := allocWages relevant (fun id => has "wage_remuneration" [id])
  let mut base : Int := 0
  for p in relevant.filter (·.year == y) do
    let wg := wageOf w p
    let who := match p.to with
      | some n => n
      | none => s!"{p.count} employee(s)"
    if !(has "wage_remuneration" [p.id]) then
      tr := tr ++ [s!"§3306: payment {p.id} to {who} ({fmt (p.count * p.amount)}) is not wages"]
    else if !(has "employer_class" [tp, p.svc, yS y]) then
      tr := tr ++ [s!"§3306(a): payment {p.id} to {who}: wages {fmt wg}, but the taxpayer is not an employer for {p.svc} service in {y}, so no tax"]
    else
      base := base + wg
      tr := tr ++ [s!"§3306(b)(1): payment {p.id} to {who}: {fmt (p.count * p.amount)} paid, wages after the $7,000 per-employee limit = {fmt wg}"]
  let futa := base * 6 / 100
  if base > 0 || relevant.any (·.year == y) then
    tr := tr ++ [s!"§3301: 6% × total wages {fmt base} = {fmt futa}"]
  let total := incomeTax + futa
  let rounded := (total + M / 2) / M
  tr := tr ++ [s!"Total: income tax {fmt incomeTax} + §3301 tax {fmt futa} = {fmt total}, rounded to the nearest dollar = {fmt (usd rounded)}"]
  pure (rounded, tr)

def encode (j : Json) : Except String (List Fact) := do
  encodeCase (← parseCase j)

def model : SpecModel :=
  { encode := encode, rules := allRules, templates := templates,
    decisions := ["married", "joint_return", "married_filing_separately", "surviving_spouse",
      "head_of_household", "rate_schedule", "qualifying_child", "qualifying_relative", "dependent",
      "exemption_for", "basic_standard_deduction", "standard_deduction_zero", "additional_amount",
      "higher_additional_amount", "applicable_amount_68b", "employer_class", "employment", "wage_remuneration"] }

end Tax

def encode := Tax.encode
def rules := Tax.allRules
def templates := Tax.templates
def amount := Tax.amount
def model := Tax.model
