import SpecKit

/-!
# Federal income tax (§§1, 2, 63, 68, 151, 152, 7703) and the employer excise tax (§§3301, 3306)

How this model is organised
===========================

* `encode` reads the case JSON (format: INPUT.md) and turns it into *given facts*:
  dates become booleans ("married at the close of the year", "younger than"),
  households become day counts ("same abode for more than half the year"), and so on.
  Legal conclusions are never drawn in `encode`; they are drawn by the rules.
* The rules are Datalog rules named after the subsection they apply. They decide
  the status questions: married (§7703), surviving spouse (§2(a)), head of household
  (§2(b)), qualifying child / qualifying relative / dependent (§152), exemptions (§151),
  standard or itemized deduction (§63), employer (§3306(a)), employment (§3306(c)) and
  wages (§3306(b)).
* `neg` may only look at given facts. A condition such as "not married" or "not a
  qualifying child of anyone" depends on derived facts, so the rules are run in
  *strata*: after each stratum `encode` computes the complement (`no_married X`,
  `no_qc_of_any X`, ...) and gives it to the later strata as a given fact. The final
  run in `./why` uses all rules together, so every decision still has its why tree.
* `amount` does the arithmetic (tax tables, deductions, exemptions with phase-out,
  the $7,000 wage base, 6 percent) and prints one trace line per step.

All money is kept exactly, in units of 1e-8 dollar (`SCALE` per dollar). Only the final
total is rounded, to the nearest dollar (half up).
-/

open Tribrach.Logic SpecKit
open Lean (Json)

namespace Law

/-! ## Money, dates, formatting -/

def SCALE : Int := 100000000

def numToScaled (n : Lean.JsonNumber) : Int := n.mantissa * SCALE / ((10 : Int) ^ n.exponent)

def padLeft (s : String) (n : Nat) (ch : Char) : String :=
  String.ofList (List.replicate (n - s.length) ch) ++ s

def trimZeros (s : String) : String :=
  let rec go (cs : List Char) (n : Nat) : List Char :=
    match cs with
    | '0' :: rest => if n > 2 then go rest (n - 1) else cs
    | _ => cs
  String.ofList (go s.toList.reverse s.length).reverse

/-- Scaled money as `$1234.56`. -/
def fmt (x : Int) : String :=
  let a := x.natAbs
  let whole := a / 100000000
  let frac := a % 100000000
  let fs := trimZeros (padLeft (toString frac) 8 '0')
  s!"{if x < 0 then "-" else ""}${whole}.{fs}"

def dollars (n : Int) : Int := n * SCALE

def roundDollars (x : Int) : Int := (x + SCALE / 2) / SCALE

def daysFromCivil (y m d : Int) : Int :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := y' / 400
  let yoe := y' - era * 400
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

def yearOf (d : Int) : Int := (civilFromDays d).1

def isLeap (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y m : Int) : Int :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

def parseDate (s : String) : Except String Int :=
  match (String.ofList (s.toList.filter (fun ch => ch != ' '))).splitOn "-" with
  | [ys, ms, ds] =>
    match ys.toInt?, ms.toInt?, ds.toInt? with
    | some y, some m, some d =>
      if m < 1 || m > 12 || d < 1 || d > daysInMonth y m then throw s!"not a valid date: \"{s}\""
      else pure (daysFromCivil y m d)
    | _, _, _ => throw s!"a date must look like YYYY-MM-DD, got \"{s}\""
  | _ => throw s!"a date must look like YYYY-MM-DD, got \"{s}\""

/-- Whole years between `born` and `d`. -/
def ageAt (born d : Int) : Int :=
  let (by_, bm, bd) := civilFromDays born
  let (y, m, dd) := civilFromDays d
  y - by_ - (if m < bm || (m == bm && dd < bd) then 1 else 0)

/-! ## The case, parsed -/

structure Person where
  name : String
  kind : String := "individual"
  born : Option Int := none
  age : Option Int := none
  died : Option Int := none
  blind : Bool := false
  nraAll : Bool := false
  nraYears : List Int := []
  gross : Int := 0
  other : Int := 0
  earned : Option Int := none
  atl : Int := 0
  agi : Option Int := none
  itemizes : Bool := false
  itemized : Int := 0
  filesJoint : Bool := false
  refundOnly : Bool := false
  usCitizen : Bool := false
  penal : List (Int × Int) := []
  depElsewhere : Bool := false
  qcElsewhere : Bool := false
  parents : List String := []

structure Marriage where
  a : String
  b : String
  date : Int
  divorce : Option Int := none
  sep : Option Int := none

structure Rel where
  person : String
  kind : String
  of : String
  since : Option Int := none

structure Mem where
  name : String
  lo : Int
  hi : Int

structure House where
  maint : Option String
  mems : List Mem
  shares : List (String × Int) := []

structure Pay where
  id : String
  employer : String
  employee : String
  count : Int
  amount : Int
  year : Int
  paid : Option Int
  svcFrom : Option Int
  svcTo : Option Int
  svc : String
  cash : Bool
  nature : String
  planGeneral : Bool
  anyway : Bool
  afterDeath : Option Bool
  inBusiness : Bool
  location : String
  american : Bool
  employerType : String
  status : List String

structure DayCount where
  employer : String
  year : Int
  days : Int
  employees : Int
  svc : String

structure Case where
  year : Int
  taxpayer : String
  use7703b : Bool
  people : List Person
  marriages : List Marriage
  rels : List Rel
  houses : List House
  pays : List Pay
  days : List DayCount

/-! ### JSON readers (a missing key or `null` is "not given") -/

def jget (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

def pStr (j : Json) (k : String) : Except String (Option String) :=
  match jget j k with
  | none => pure none
  | some (.str s) => pure (some s)
  | some _ => throw s!"\"{k}\" must be a string"

def reqStr (j : Json) (k : String) : Except String String := do
  match ← pStr j k with
  | some s => pure s
  | none => throw s!"missing \"{k}\""

def pBool (j : Json) (k : String) : Except String (Option Bool) :=
  match jget j k with
  | none => pure none
  | some (.bool b) => pure (some b)
  | some _ => throw s!"\"{k}\" must be true or false"

def pMoney (j : Json) (k : String) : Except String (Option Int) :=
  match jget j k with
  | none => pure none
  | some (.num n) => pure (some (numToScaled n))
  | some _ => throw s!"\"{k}\" must be a number of dollars"

def pInt (j : Json) (k : String) : Except String (Option Int) :=
  match jget j k with
  | none => pure none
  | some (.num n) =>
    let sc := (10 : Int) ^ n.exponent
    if n.mantissa % sc == 0 then pure (some (n.mantissa / sc)) else throw s!"\"{k}\" must be a whole number"
  | some _ => throw s!"\"{k}\" must be a whole number"

def pDate (j : Json) (k : String) : Except String (Option Int) := do
  match ← pStr j k with
  | none => pure none
  | some s => do
    match parseDate s with
    | .ok d => pure (some d)
    | .error e => throw s!"\"{k}\": {e}"

def pStrs (j : Json) (k : String) : Except String (List String) :=
  match jget j k with
  | none => pure []
  | some (.str s) => pure [s]
  | some (.arr a) => a.toList.mapM (fun x => match x with
      | .str s => pure s
      | _ => throw s!"\"{k}\" must be a list of strings")
  | some _ => throw s!"\"{k}\" must be a list of strings"

def pArr (j : Json) (k : String) : Except String (List Json) :=
  match jget j k with
  | none => pure []
  | some (.arr a) => pure a.toList
  | some _ => throw s!"\"{k}\" must be a list"

def objKeys (j : Json) : List String :=
  match j with
  | .obj kvs => kvs.toList.map (·.1)
  | _ => []

/-- A misspelled key would silently change the answer, so unknown keys are an error. -/
def checkKeys (what : String) (j : Json) (allowed : List String) : Except String Unit := do
  match j with
  | .obj _ =>
    for k in objKeys j do
      if !(allowed.contains k || ["note", "comment", "description"].contains k) then
        throw s!"unknown field \"{k}\" in {what}; allowed: {allowed}"
  | _ => throw s!"{what} must be an object"

def reqInt (j : Json) (k : String) : Except String Int := do
  match ← pInt j k with
  | some n => pure n
  | none => throw s!"missing \"{k}\""

def oneOf (what : String) (allowed : List String) (s : String) : Except String String :=
  if allowed.contains s then pure s
  else throw s!"{what} must be one of {allowed}, got \"{s}\""

def BIG : Int := 100000000

def parsePerson (j : Json) : Except String Person := do
  checkKeys "a person" j ["name", "kind", "born", "age", "died", "blind", "nonresident_alien", "gross_income",
    "other_income", "earned_income", "above_the_line_deductions", "adjusted_gross_income", "itemizes",
    "itemized_deductions", "files_joint_return", "joint_return_only_for_refund", "us_citizen",
    "penal_commitments", "dependent_of_another_taxpayer", "qualifying_child_of_another_taxpayer", "parents"]
  let name ← reqStr j "name"
  let kind ← oneOf "\"kind\"" ["individual", "estate", "trust", "common_trust_fund", "partnership", "corporation", "other"]
    ((← pStr j "kind").getD "individual")
  let nraAll ← (match jget j "nonresident_alien" with
    | some (.bool b) => pure b
    | some (.arr _) => pure false
    | none => pure false
    | some _ => throw "\"nonresident_alien\" must be true/false or a list of years")
  let nraYears ← (match jget j "nonresident_alien" with
    | some (.arr a) => a.toList.mapM (fun x => match x with
        | .num n => pure (n.mantissa / ((10 : Int) ^ n.exponent))
        | _ => throw "\"nonresident_alien\" years must be numbers")
    | _ => pure [])
  let penal ← (← pArr j "penal_commitments").mapM (fun e => do
    checkKeys "a penal commitment" e ["from", "to"]
    let lo := (← pDate e "from").getD (-BIG)
    let hi := (← pDate e "to").getD BIG
    pure (lo, hi))
  pure {
    name := name, kind := kind,
    born := (← pDate j "born"), age := (← pInt j "age"), died := (← pDate j "died"),
    blind := (← pBool j "blind").getD false, nraAll := nraAll, nraYears := nraYears,
    gross := (← pMoney j "gross_income").getD 0, other := (← pMoney j "other_income").getD 0,
    earned := (← pMoney j "earned_income"), atl := (← pMoney j "above_the_line_deductions").getD 0,
    agi := (← pMoney j "adjusted_gross_income"),
    itemizes := (← pBool j "itemizes").getD false, itemized := (← pMoney j "itemized_deductions").getD 0,
    filesJoint := (← pBool j "files_joint_return").getD false,
    refundOnly := (← pBool j "joint_return_only_for_refund").getD false,
    usCitizen := (← pBool j "us_citizen").getD false, penal := penal,
    depElsewhere := (← pBool j "dependent_of_another_taxpayer").getD false,
    qcElsewhere := (← pBool j "qualifying_child_of_another_taxpayer").getD false,
    parents := (← pStrs j "parents") }

def parseMarriage (j : Json) : Except String Marriage := do
  checkKeys "a marriage" j ["spouses", "date", "divorce", "separate_maintenance"]
  match ← pStrs j "spouses" with
  | [a, b] =>
    pure {
      a := a, b := b, date := (← pDate j "date").getD (-BIG), divorce := (← pDate j "divorce"),
           sep := (← pDate j "separate_maintenance") }
  | _ => throw "a marriage needs \"spouses\": [name, name]"

def parseRel (j : Json) : Except String Rel := do
  checkKeys "a relation" j ["person", "is", "of", "since"]
  pure { person := (← reqStr j "person"), kind := (← reqStr j "is"), of := (← reqStr j "of"),
         since := (← pDate j "since") }

def parseHouse (j : Json) : Except String House := do
  checkKeys "a household" j ["maintained_by", "cost_shares", "members", "from", "to"]
  let lo := (← pDate j "from").getD (-BIG)
  let hi := (← pDate j "to").getD BIG
  let mems ← (← pArr j "members").mapM (fun m => match m with
    | .str s => pure ({ name := s, lo := lo, hi := hi } : Mem)
    | .obj _ => do
      checkKeys "a household member" m ["person", "from", "to"]
      pure ({ name := (← reqStr m "person"), lo := (← pDate m "from").getD lo, hi := (← pDate m "to").getD hi } : Mem)
    | _ => throw "a household member is a name or {\"person\": ..., \"from\": ..., \"to\": ...}")
  -- `cost_shares`: who furnishes how much of the cost of the home. Whoever furnishes OVER HALF of the
  -- total (§2(a)(1), §2(b)(1), §7703(b)(2)) maintains the household; if nobody does, nobody maintains it.
  let shares ← (match jget j "cost_shares" with
    | none => pure []
    | some (.obj kvs) => kvs.toList.mapM (fun kv => match kv.2 with
        | .num n => if numToScaled n < 0 then throw "\"cost_shares\" amounts cannot be negative" else pure (kv.1, numToScaled n)
        | _ => throw "\"cost_shares\" must map names to numbers (dollars or percent)")
    | some _ => throw "\"cost_shares\" must map names to numbers (dollars or percent)")
  let total := shares.foldl (fun acc e => acc + e.2) 0
  let derived : Option String := (shares.find? (fun e => 2 * e.2 > total)).map (·.1)
  let given ← pStr j "maintained_by"
  let maint ← (if shares.isEmpty then pure given
    else match given with
      | some g => if some g == derived then pure given
                  else throw s!"\"maintained_by\": \"{g}\" contradicts \"cost_shares\" (only someone who furnishes over half maintains the household); drop one of the two"
      | none => pure derived)
  pure { maint := maint, mems := mems, shares := shares }

def payStatuses : List String :=
  ["student", "student_spouse", "patient", "student_nurse", "h2a_alien", "us_citizen",
   "committed_to_penal_institution", "spouse_of_employer", "child_of_employer",
   "parent_of_employer", "under_21"]

def parsePay (taxpayer : String) (i : Nat) (j : Json) : Except String Pay := do
  checkKeys "a payment" j ["id", "employer", "employee", "count", "amount", "year", "paid", "service_from",
    "service_to", "service", "medium", "nature", "under_plan_for_employees_generally",
    "would_have_been_paid_anyway", "paid_after_calendar_year_of_death", "in_course_of_trade_or_business",
    "location", "american_employer", "employer_type", "employee_status"]
  let paid ← pDate j "paid"
  let svcFrom ← pDate j "service_from"
  let svcTo ← pDate j "service_to"
  let year ← (match ← pInt j "year" with
    | some y => pure y
    | none => match paid, svcTo with
      | some d, _ => pure (yearOf d)
      | none, some d => pure (yearOf d)
      | none, none => throw "a payment needs \"year\" (or \"paid\")")
  let amount ← (match ← pMoney j "amount" with
    | some a => pure a
    | none => throw "a payment needs \"amount\" (dollars paid to each employee)")
  let svc ← oneOf "\"service\"" ["general", "agricultural", "domestic"] ((← pStr j "service").getD "general")
  let nature ← oneOf "\"nature\"" ["pay", "sickness_accident_plan", "death_plan", "termination_plan", "survivor_payment"]
    ((← pStr j "nature").getD "pay")
  let location ← oneOf "\"location\"" ["united_states", "abroad", "contiguous_country_with_agreement"]
    ((← pStr j "location").getD "united_states")
  let et ← oneOf "\"employer_type\"" ["private", "us_government", "state", "foreign_government",
      "international_organization", "school", "hospital", "nurses_training_school"]
    ((← pStr j "employer_type").getD "private")
  let status ← (← pStrs j "employee_status").mapM (oneOf "\"employee_status\" entry" payStatuses)
  let medium ← oneOf "\"medium\"" ["cash", "non_cash"] ((← pStr j "medium").getD "cash")
  pure {
         id := (← pStr j "id").getD s!"p{i + 1}", employer := (← pStr j "employer").getD taxpayer,
         employee := (← pStr j "employee").getD s!"employee{i + 1}",
         count := (← pInt j "count").getD 1, amount := amount, year := year, paid := paid, svcFrom := svcFrom, svcTo := svcTo, svc := svc,
         cash := medium == "cash", nature := nature,
         planGeneral := (← pBool j "under_plan_for_employees_generally").getD true,
         anyway := (← pBool j "would_have_been_paid_anyway").getD false,
         afterDeath := (← pBool j "paid_after_calendar_year_of_death"),
         inBusiness := (← pBool j "in_course_of_trade_or_business").getD true,
         location := location, american := (← pBool j "american_employer").getD true,
         employerType := et, status := status }

def parseDays (taxpayer : String) (j : Json) : Except String DayCount := do
  checkKeys "an employment_days entry" j ["employer", "year", "days", "employees", "service"]
  pure {
         employer := (← pStr j "employer").getD taxpayer, year := (← reqInt j "year"),
         days := (← reqInt j "days"), employees := (← pInt j "employees").getD 1,
         svc := ← oneOf "\"service\"" ["general", "agricultural", "domestic"] ((← pStr j "service").getD "general") }

def parseCase (j : Json) : Except String Case := do
  checkKeys "the case" j ["taxpayer", "year", "options", "people", "marriages", "relations", "households",
    "payments", "employment_days", "question", "expected_tax"]
  let year ← reqInt j "year"
  let taxpayer ← reqStr j "taxpayer"
  let opts := (jget j "options").getD (Json.mkObj [])
  checkKeys "\"options\"" opts ["section_7703_b"]
  let people ← (← pArr j "people").mapM parsePerson
  let marriages ← (← pArr j "marriages").mapM parseMarriage
  let rels ← (← pArr j "relations").mapM parseRel
  let houses ← (← pArr j "households").mapM parseHouse
  let pays ← (← pArr j "payments").toArray.mapIdxM (fun i p => parsePay taxpayer i p)
  let days ← (← pArr j "employment_days").mapM (parseDays taxpayer)
  -- names that are only mentioned (in a marriage, relation, household ...) become plain people
  let mentioned : List String :=
    [taxpayer] ++ marriages.flatMap (fun m => [m.a, m.b]) ++ rels.flatMap (fun r => [r.person, r.of]) ++
    people.flatMap (·.parents) ++
    houses.flatMap (fun h => h.maint.toList ++ h.mems.map (·.name))
  let known := people.map (·.name)
  let extra := (mentioned.foldl (fun acc n => if known.contains n || acc.contains n then acc else acc ++ [n]) [])
  let people := people ++ extra.map (fun n => { name := n : Person })
  let dupNames := people.filter (fun p => (people.filter (·.name == p.name)).length > 1)
  if !dupNames.isEmpty then throw s!"person listed twice: {(dupNames.map (·.name))}"
  let ids := pays.toList.map (·.id)
  if (ids.filter (fun i => (ids.filter (· == i)).length > 1)).length > 0 then throw "payment ids must be unique"
  pure {
         year := year, taxpayer := taxpayer, use7703b := (← pBool opts "section_7703_b").getD true,
         people := people, marriages := marriages, rels := rels, houses := houses, pays := pays.toList, days := days }

/-! ## Helpers over a case -/

def Case.yStart (cs : Case) : Int := daysFromCivil cs.year 1 1
def Case.yEnd (cs : Case) : Int := daysFromCivil cs.year 12 31
def Case.yDays (cs : Case) : Int := cs.yEnd - cs.yStart + 1
def Case.person? (cs : Case) (n : String) : Option Person := cs.people.find? (·.name == n)
def Case.diedOf (cs : Case) (n : String) : Option Int := (cs.person? n).bind (·.died)
def Case.names (cs : Case) : List String := cs.people.map (·.name)

def Marriage.decree (m : Marriage) : Option Int :=
  match m.divorce, m.sep with
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, some b => some b
  | none, none => none

/-- The marriage subsisted at some time in the taxable year (a decree of separate
maintenance does not end it; a divorce or a death does). -/
def Case.inForceSometime (cs : Case) (m : Marriage) : Bool :=
  decide (m.date ≤ cs.yEnd) && (m.divorce.all (fun d => decide (d ≥ cs.yStart))) &&
  ((cs.diedOf m.a).all (fun d => decide (d ≥ cs.yStart))) && ((cs.diedOf m.b).all (fun d => decide (d ≥ cs.yStart)))

def Case.partners (cs : Case) (n : String) : List String :=
  cs.marriages.filterMap (fun m =>
    if !cs.inForceSometime m then none
    else if m.a == n then some m.b else if m.b == n then some m.a else none)

def relIsChild (k : String) : Bool := ["child", "son", "daughter"].contains k
def relIsParent (k : String) : Bool := ["parent", "father", "mother"].contains k

/-- (child, parent) pairs from relations and `parents` lists. -/
def Case.childPairs (cs : Case) : List (String × String) :=
  (cs.rels.filter (fun r => r.since.all (fun d => decide (d ≤ cs.yEnd)))).filterMap (fun r => if relIsChild r.kind then some (r.person, r.of)
                              else if relIsParent r.kind then some (r.of, r.person) else none) ++
  cs.people.flatMap (fun p => p.parents.map (fun q => (p.name, q)))

def Case.ageClose (cs : Case) (p : Person) : Option Int :=
  match p.age with
  | some a => some a
  | none => p.born.map (fun b => cs.year - yearOf b)

/-- Age used for "attained age 65 before the close of the year": for someone who died during
the year, the age at death. -/
def Case.ageForAged (cs : Case) (p : Person) : Option Int :=
  match p.born, p.died with
  | some b, some d => if cs.yStart ≤ d && d ≤ cs.yEnd then some (ageAt b d) else cs.ageClose p
  | _, _ => cs.ageClose p

def relFacts (r : Rel) : Except String (List Fact) :=
  let p := r.person
  let o := r.of
  if relIsChild r.kind then pure [fact "child_of" [p, o]]
  else if relIsParent r.kind then pure [fact "child_of" [o, p]]
  else if ["stepchild", "stepson", "stepdaughter"].contains r.kind then pure [fact "stepchild_of" [p, o]]
  else if ["stepparent", "stepfather", "stepmother"].contains r.kind then pure [fact "stepchild_of" [o, p]]
  else if ["sibling", "brother", "sister"].contains r.kind then pure [fact "sibling_of" [p, o], fact "sibling_of" [o, p]]
  else if ["stepsibling", "stepbrother", "stepsister"].contains r.kind then
    pure [fact "step_sibling_of" [p, o], fact "step_sibling_of" [o, p]]
  else if ["grandchild", "grandson", "granddaughter", "great_grandchild", "descendant"].contains r.kind then
    pure [fact "descendant_of" [p, o]]
  else if ["grandparent", "grandfather", "grandmother", "great_grandparent", "ancestor"].contains r.kind then
    pure [fact "descendant_of" [o, p]]
  else if ["niece_nephew", "niece", "nephew"].contains r.kind then pure [fact "niece_nephew_of" [p, o]]
  else if ["aunt_uncle", "aunt", "uncle"].contains r.kind then pure [fact "aunt_uncle_of" [p, o]]
  else if ["in_law", "son_in_law", "daughter_in_law", "father_in_law", "mother_in_law", "brother_in_law",
           "sister_in_law", "parent_in_law", "child_in_law", "sibling_in_law"].contains r.kind then
    pure [fact "in_law_of" [p, o]]
  else if ["other", "unrelated", "cousin", "friend", "roommate", "none", "tenant", "employee", "employer"].contains r.kind then
    pure []
  else throw s!"unknown relation \"{r.kind}\" (see INPUT.md for the list)"

/-! ### Households: day counts -/

def clip (cs : Case) (m : Mem) : Option Mem :=
  let lo := max m.lo cs.yStart
  let hi := min m.hi cs.yEnd
  if lo ≤ hi then some { m with lo, hi } else none

def Case.mems (cs : Case) (h : House) (n : String) : List Mem :=
  (h.mems.filter (·.name == n)).filterMap (clip cs)

def interIvs (xs ys : List Mem) : List (Int × Int) :=
  xs.flatMap (fun x => ys.filterMap (fun y =>
    let lo := max x.lo y.lo
    let hi := min x.hi y.hi
    if lo ≤ hi then some (lo, hi) else none))

def mergedLen (ivs : List (Int × Int)) : Int :=
  let sorted := (ivs.toArray.qsort (fun a b => a.1 < b.1)).toList
  let (total, _) := sorted.foldl (fun (acc : Int × Int) iv =>
    let (t, covered) := acc            -- covered = last day already counted
    if iv.2 ≤ covered then (t, covered)
    else
      let start := max iv.1 (covered + 1)
      (t + (iv.2 - start + 1), iv.2)) (0, -BIG * 10)
  total

def Case.pairLen (cs : Case) (x y : String) : Int :=
  mergedLen (cs.houses.flatMap (fun h => interIvs (cs.mems h x) (cs.mems h y)))

def Case.homeLen (cs : Case) (a x : String) : Int :=
  mergedLen ((cs.houses.filter (·.maint == some a)).flatMap (fun h => interIvs (cs.mems h a) (cs.mems h x)))

def Case.maintainedLen (cs : Case) (a x : String) : Int :=
  mergedLen ((cs.houses.filter (·.maint == some a)).flatMap (fun h => (cs.mems h x).map (fun m => (m.lo, m.hi))))

/-- The days of the taxable year on which the person was alive. -/
def Case.alive (cs : Case) (n : String) : Int × Int :=
  match cs.person? n with
  | some p => (max cs.yStart (p.born.getD (-BIG)), min cs.yEnd (p.died.getD BIG))
  | none => (cs.yStart, cs.yEnd)

/-- Number of days of the year on which both were alive. -/
def Case.bothAlive (cs : Case) (x y : String) : Int :=
  let (a, b) := cs.alive x
  let (c, d) := cs.alive y
  max 0 (min b d - max a c + 1)

def Case.aliveLen (cs : Case) (x : String) : Int :=
  let (a, b) := cs.alive x
  max 0 (b - a + 1)

def Case.spouseInHouseholdLast6 (cs : Case) (a : String) : Bool :=
  let july1 := daysFromCivil cs.year 7 1
  let ps := cs.partners a
  (cs.houses.filter (·.maint == some a)).any (fun h =>
    ps.any (fun s => (cs.mems h s).any (fun m => decide (m.hi ≥ july1))))

/-! ## Given facts -/

def yr (n : Int) : String := toString n

def Case.payStart (_cs : Case) (p : Pay) : Int := p.svcFrom.getD (p.paid.getD (daysFromCivil p.year 1 1))
def Case.payEnd (_cs : Case) (p : Pay) : Int := p.svcTo.getD (p.paid.getD (daysFromCivil p.year 12 31))

def Case.sumPay (cs : Case) (f : Pay → Bool) : Int :=
  (cs.pays.filter f).foldl (fun acc q => acc + q.amount * q.count) 0

def Case.sumDays (cs : Case) (f : DayCount → Bool) : Int :=
  (cs.days.filter f).foldl (fun acc d => acc + d.days) 0

def payFacts (cs : Case) (p : Pay) : List Fact := Id.run do
  let id := p.id
  let mut fs : List Fact := [fact "payment" [id], fact "pay_employer" [id, p.employer],
    fact "pay_employee" [id, p.employee], fact "pay_year" [id, yr p.year]]
  fs := fs ++ [fact (if p.svc == "agricultural" then "svc_agri" else if p.svc == "domestic" then "svc_domestic" else "svc_general") [id]]
  fs := fs ++ [fact (if p.cash then "cash" else "non_cash") [id]]
  if !p.inBusiness then fs := fs ++ [fact "outside_business_course" [id]]
  if p.location == "united_states" then fs := fs ++ [fact "svc_in_us" [id]]
  if p.location == "abroad" then fs := fs ++ [fact "svc_abroad" [id]]
  if p.american then fs := fs ++ [fact "american_employer" [id]]
  fs := fs ++ [fact "employer_type" [id, p.employerType]]
  if p.planGeneral then fs := fs ++ [fact "plan_general" [id]]
  if p.nature == "sickness_accident_plan" then fs := fs ++ [fact "plan_sickness" [id]]
  if p.nature == "death_plan" then fs := fs ++ [fact "plan_death" [id]]
  if p.nature == "termination_plan" then fs := fs ++ [fact "term_death_or_disability" [id]]
  if p.anyway then fs := fs ++ [fact "paid_anyway" [id]]
  let ep := cs.person? p.employee
  let s := cs.payStart p
  let e := cs.payEnd p
  let st := p.status
  if p.nature == "survivor_payment" then fs := fs ++ [fact "survivor_payment" [id]]
  let afterDeath := match p.afterDeath with
    | some b => b
    | none => match ep.bind (·.died) with
      | some d => decide (yearOf d < p.year)
      | none => false
  if afterDeath then fs := fs ++ [fact "after_death_year" [id]]
  if st.contains "us_citizen" || ep.any (·.usCitizen) then fs := fs ++ [fact "emp_us_citizen" [id]]
  if st.contains "h2a_alien" then fs := fs ++ [fact "emp_h2a_alien" [id]]
  if st.contains "student" then fs := fs ++ [fact "emp_student" [id]]
  if st.contains "student_spouse" then fs := fs ++ [fact "emp_student_spouse" [id]]
  if st.contains "patient" then fs := fs ++ [fact "emp_patient" [id]]
  if st.contains "student_nurse" then fs := fs ++ [fact "emp_student_nurse" [id]]
  if st.contains "committed_to_penal_institution" ||
     ep.any (fun q => q.penal.any (fun lh => decide (lh.1 ≤ s) && decide (e ≤ lh.2))) then
    fs := fs ++ [fact "emp_penal" [id]]
  let spouse := cs.marriages.any (fun m =>
    ((m.a == p.employee && m.b == p.employer) || (m.b == p.employee && m.a == p.employer)) &&
    decide (m.date ≤ s) && !(m.divorce.any (fun d => decide (d ≤ s))) &&
    !((cs.diedOf m.a).any (fun d => decide (d < s))) && !((cs.diedOf m.b).any (fun d => decide (d < s))))
  if st.contains "spouse_of_employer" || spouse then fs := fs ++ [fact "emp_spouse_of_employer" [id]]
  if st.contains "child_of_employer" || cs.childPairs.contains (p.employee, p.employer) then
    fs := fs ++ [fact "emp_child_of_employer" [id]]
  if st.contains "parent_of_employer" || cs.childPairs.contains (p.employer, p.employee) then
    fs := fs ++ [fact "emp_parent_of_employer" [id]]
  let under21 := match ep with
    | some q => match q.born with
      | some b => decide (ageAt b s < 21)
      | none => match q.age with
        | some a => decide (a - (cs.year - yearOf s) < 21)
        | none => false
    | none => false
  if st.contains "under_21" || under21 then fs := fs ++ [fact "emp_under_21" [id]]
  -- thresholds that look at remuneration (not wages), for the "employment" definition
  let yrs := [p.year, p.year - 1]
  if yrs.any (fun y => decide (cs.sumPay (fun q => q.employer == p.employer && q.year == y && q.svc == "agricultural" && q.cash) ≥ dollars 20000)) then
    fs := fs ++ [fact "ag_cash_20k" [id]]
  if yrs.any (fun y => decide (cs.sumDays (fun d => d.employer == p.employer && d.year == y && d.svc == "agricultural" && d.employees ≥ 5) ≥ 10)) then
    fs := fs ++ [fact "ag_days" [id]]
  if yrs.any (fun y => decide (cs.sumPay (fun q => q.employer == p.employer && q.year == y && q.svc == "domestic" && q.cash) ≥ dollars 1000)) then
    fs := fs ++ [fact "dom_cash_1000" [id]]
  pure fs

def baseFacts (cs : Case) : Except String (List Fact) := do
  let ys := cs.yStart
  let ye := cs.yEnd
  let mut fs : List Fact := [fact "tax_year" [yr cs.year], fact "taxpayer" [cs.taxpayer],
    fact "tax_or_prior_year" [yr cs.year], fact "tax_or_prior_year" [yr (cs.year - 1)],
    fact "preceding_year" [yr (cs.year - 1)], fact "preceding_year" [yr (cs.year - 2)]]
  if cs.use7703b then fs := fs ++ [fact "applies_7703b"]
  for p in cs.people do
    let n := p.name
    fs := fs ++ [fact "person" [n]]
    if p.kind == "individual" then fs := fs ++ [fact "individual" [n]]
    if ["estate", "trust", "common_trust_fund", "partnership"].contains p.kind then
      fs := fs ++ [fact "estate_trust_partnership" [n]]
    if (p.born.all (fun b => decide (b ≤ ye))) && (p.died.all (fun d => decide (d ≥ ys))) then
      fs := fs ++ [fact "alive_in_year" [n]]
    if p.blind then fs := fs ++ [fact "blind" [n]]
    if p.itemizes then fs := fs ++ [fact "itemizes" [n]]
    if p.refundOnly then fs := fs ++ [fact "refund_only" [n]]
    if p.nraAll || p.nraYears.contains cs.year then fs := fs ++ [fact "nra" [n]]
    for y in [cs.year - 2, cs.year - 1, cs.year] do
      if p.nraAll || p.nraYears.contains y then fs := fs ++ [fact "nra_year" [n, yr y]]
    if p.gross == 0 && p.other == 0 then fs := fs ++ [fact "has_no_income" [n]]
    if p.depElsewhere then fs := fs ++ [fact "dep_elsewhere" [n]]
    if p.qcElsewhere then fs := fs ++ [fact "qc_elsewhere" [n]]
    match cs.ageClose p with
    | some a => if a < 25 then fs := fs ++ [fact "under25" [n]]
    | none => pure ()
    match cs.ageForAged p with
    | some a => if a ≥ 65 then fs := fs ++ [fact "aged65" [n]]
    | none => pure ()
    match p.died with
    | some d =>
      if d ≤ ye then fs := fs ++ [fact "died_by_close" [n]]
      if ys ≤ d && d ≤ ye then fs := fs ++ [fact "died_in_year" [n]]
    | none => pure ()
    let ps := cs.partners n
    if !ps.isEmpty && (p.filesJoint || ps.any (fun q => (cs.person? q).any (·.filesJoint))) then
      fs := fs ++ [fact "claimed_joint" [n]]
    if cs.spouseInHouseholdLast6 n then fs := fs ++ [fact "spouse_in_household_last6" [n]]
  -- pairs of people: ages, shared abode, maintained homes
  for a in cs.names do
    for b in cs.names do
      if a != b then
        fs := fs ++ [fact "distinct" [a, b]]
        match cs.person? a, cs.person? b with
        | some pa, some pb =>
          match pa.born, pb.born with
          | some ba, some bb => if ba > bb then fs := fs ++ [fact "younger" [a, b]]
          | _, _ =>
            match cs.ageClose pa, cs.ageClose pb with
            | some xa, some xb => if xa < xb then fs := fs ++ [fact "younger" [a, b]]
            | _, _ => fs := fs ++ [fact "age_unknown" [a, b]]
        | _, _ => pure ()
        let n := cs.pairLen a b
        if 2 * n > cs.yDays then fs := fs ++ [fact "abode_over_half" [a, b]]
        if n == cs.bothAlive a b && n > 0 then fs := fs ++ [fact "abode_all_year" [a, b]]
        let h := cs.homeLen a b
        if 2 * h > cs.yDays then fs := fs ++ [fact "maintains_home_over_half" [a, b]]
        if h == cs.bothAlive a b && h > 0 then fs := fs ++ [fact "maintains_home_all_year" [a, b]]
        let m := cs.maintainedLen a b
        if m == cs.aliveLen b && m > 0 then fs := fs ++ [fact "maintains_household_all_year" [a, b]]
  -- marriages
  let mut seen : List (String × String) := []
  for m in cs.marriages do
    if seen.contains (m.a, m.b) || seen.contains (m.b, m.a) then
      throw s!"{m.a} and {m.b} are listed in two marriages; list each couple once"
    seen := (m.a, m.b) :: seen
    let dec := m.decree
    for (x, y) in [(m.a, m.b), (m.b, m.a)] do
      if m.date ≤ ye && (cs.diedOf x).all (fun d => decide (d ≥ ys)) then fs := fs ++ [fact "wed_by_close" [x, y]]
      if dec.any (fun d => decide (d ≤ ye)) then fs := fs ++ [fact "decreed_by_close" [x, y]]
      if m.date ≤ ye && !(m.divorce.any (fun d => decide (d ≤ ye))) then fs := fs ++ [fact "affinity" [x, y]]
      if cs.inForceSometime m then fs := fs ++ [fact "spouse_at_some_time" [x, y]]
      match cs.diedOf y with
      | some dy =>
        if ys ≤ dy && dy ≤ ye then
          if m.date ≤ dy then fs := fs ++ [fact "wed_by_death" [x, y]]
          if dec.any (fun d => decide (d ≤ dy)) then fs := fs ++ [fact "decreed_by_death" [x, y]]
        let yd := yearOf dy
        if (yd == cs.year - 1 || yd == cs.year - 2) && m.date ≤ dy && !(dec.any (fun d => decide (d ≤ dy))) then
          fs := fs ++ [fact "spouse_died" [x, y, yr yd]]
        if cs.marriages.any (fun m2 =>
            ((m2.a == x && m2.b != y) || (m2.b == x && m2.a != y)) && decide (m2.date > dy) && decide (m2.date ≤ ye)) then
          fs := fs ++ [fact "remarried" [x, y]]
      | none => pure ()
  for r in cs.rels do
    -- a relationship that only begins after the taxable year does not exist in it
    let rf ← relFacts r   -- (also checks the kind of relation)
    if r.since.all (fun d => decide (d ≤ ye)) then fs := fs ++ rf
  for (ch, pa) in cs.childPairs do
    fs := fs ++ [fact "child_of" [ch, pa]]
  for p in cs.pays do
    fs := fs ++ payFacts cs p
  pure fs

/-! ## Wages: the $7,000 base, and the facts the employer tests need -/

def payDate (p : Pay) : Int := p.paid.getD (p.svcTo.getD (daysFromCivil p.year 1 1))

/-- For each payment that counts as remuneration, the part of it (per employee) that is
"wages" after the $7,000 base of §3306(b)(1): payments to one employee by one employer in one
calendar year count in date order until $7,000 has been paid. -/
def wagePortions (cs : Case) (cand : String → Bool) : List (String × Int) :=
  let ps := ((cs.pays.zip (List.range cs.pays.length)).filter (fun pi => cand pi.1.id && decide (pi.1.amount > 0))).toArray.qsort
      (fun a b => decide (payDate a.1 < payDate b.1) || (payDate a.1 == payDate b.1 && decide (a.2 < b.2))) |>.toList
  let r := ps.foldl (fun (acc : List (String × Int) × List (String × Int)) pi =>
      let p := pi.1
      let key := s!"{p.employer}|{p.employee}|{p.year}"
      let used := ((acc.1.find? (fun e => e.1 == key)).map (·.2)).getD 0
      let portion := min p.amount (max 0 (dollars 7000 - used))
      ((key, used + portion) :: acc.1.filter (fun e => e.1 != key), acc.2 ++ [(p.id, portion)])) ([], [])
  r.2

def Case.wagesOf (cs : Case) (ports : List (String × Int)) (f : Pay → Bool) : Int :=
  cs.pays.foldl (fun acc p =>
    if f p then acc + (((ports.find? (fun e => e.1 == p.id)).map (·.2)).getD 0) * p.count else acc) 0

def employerFacts (cs : Case) (cand : String → Bool) : List Fact :=
  let ports := wagePortions cs cand
  let keys := (cs.pays.map (fun p => (p.employer, p.year)) ++ cs.days.map (fun d => (d.employer, d.year))).eraseDups
  keys.flatMap (fun (e, y) =>
    let w1 := cs.wagesOf ports (fun p => p.employer == e && p.year == y && p.svc != "domestic")
    let w2 := cs.wagesOf ports (fun p => p.employer == e && p.year == y && p.svc == "agricultural")
    let w3 := cs.wagesOf ports (fun p => p.employer == e && p.year == y && p.svc == "domestic" && p.cash)
    let d1 := cs.sumDays (fun d => d.employer == e && d.year == y && d.svc != "domestic" && d.employees ≥ 1)
    let d2 := cs.sumDays (fun d => d.employer == e && d.year == y && d.svc == "agricultural" && d.employees ≥ 5)
    (if w1 ≥ dollars 1500 then [fact "wages_1500" [e, yr y]] else []) ++
    (if w2 ≥ dollars 20000 then [fact "ag_wages_20000" [e, yr y]] else []) ++
    (if w3 ≥ dollars 1000 then [fact "dom_wages_1000" [e, yr y]] else []) ++
    (if d1 ≥ 10 then [fact "ten_days" [e, yr y]] else []) ++
    (if d2 ≥ 10 then [fact "ag_ten_days" [e, yr y]] else []))

/-! ## Rules -/

def R (name : String) (head : Atom) (body : List Atom) (neg : List Atom := []) : Rule :=
  { name := name, head := head, body := body, neg := neg }
def u (p x : String) : Atom := atom p [v x]
def b2 (p x y : String) : Atom := atom p [v x, v y]
def b3 (p x y z : String) : Atom := atom p [v x, v y, v z]
def uc (p x k : String) : Atom := atom p [v x, c k]

/-- Marital status, relationships, joint-return bar. -/
def stage0 : List Rule := [
  R "§7703(a)(1), (a)(2): married at the close of the taxable year, unless legally separated under a decree"
    (b2 "married_to" "A" "B") [b2 "wed_by_close" "A" "B"] [b2 "decreed_by_close" "A" "B", u "died_by_close" "B"],
  R "§7703(a)(1): the spouse died during the taxable year, so marital status is determined as of the time of death"
    (b2 "married_to" "A" "B") [b2 "wed_by_death" "A" "B", u "died_in_year" "B"] [b2 "decreed_by_death" "A" "B"],
  R "§7703(a): a married individual" (u "married_a" "A") [b2 "married_to" "A" "B"],
  R "§2(b)(2)(B): at some time during the taxable year the spouse is a nonresident alien"
    (u "nra_spouse" "A") [b2 "spouse_at_some_time" "A" "B", u "nra" "B"],
  R "§2(b)(2)(C): the spouse (not a nonresident alien) died during the taxable year, so the taxpayer is considered married"
    (u "considered_married" "A") [b2 "wed_by_death" "A" "B", u "died_in_year" "B"] [b2 "decreed_by_death" "A" "B", u "nra" "B"],
  R "§2(a)(2)(B): no joint return may be made if the taxpayer is a nonresident alien"
    (u "joint_barred" "A") [u "nra" "A"],
  R "§2(a)(2)(B): no joint return may be made if the spouse is a nonresident alien"
    (u "joint_barred" "A") [u "nra_spouse" "A"],
  -- relationships (§152(c)(2), (d)(2))
  R "§152(c)(2)(A), (d)(2)(A): a child is a descendant"
    (b2 "descendant_of" "X" "Y") [b2 "child_of" "X" "Y"],
  R "§152(c)(2)(A), (d)(2)(A): a descendant of a child is a descendant"
    (b2 "descendant_of" "X" "Z") [b2 "child_of" "X" "Y", b2 "descendant_of" "Y" "Z"],
  R "§152(c)(2)(B), (d)(2)(B): brother or sister (a common parent)"
    (b2 "sibling_of" "X" "Y") [b2 "child_of" "X" "P", b2 "child_of" "Y" "P", b2 "distinct" "X" "Y"],
  R "§152(c)(2)(B), (d)(2)(B): stepbrother or stepsister (children of two people who are married)"
    (b2 "step_sibling_of" "X" "Y") [b2 "affinity" "P" "Q", b2 "child_of" "X" "P", b2 "child_of" "Y" "Q", b2 "distinct" "X" "Y"],
  R "§2(a)(1)(B), §152(d)(2)(D): stepchild (child of the taxpayer's spouse)"
    (b2 "stepchild_of" "C" "P") [b2 "affinity" "P" "S", b2 "child_of" "C" "S"] [b2 "child_of" "C" "P"],
  R "§152(d)(2)(D): stepfather or stepmother" (b2 "stepparent_of" "S" "T") [b2 "stepchild_of" "T" "S"],
  R "§152(c)(2)(B): a descendant of a brother or sister"
    (b2 "descendant_of_sibling" "X" "T") [b2 "sibling_of" "S" "T", b2 "descendant_of" "X" "S"],
  R "§152(c)(2)(B): a descendant of a stepbrother or stepsister"
    (b2 "descendant_of_sibling" "X" "T") [b2 "step_sibling_of" "S" "T", b2 "descendant_of" "X" "S"],
  R "§152(d)(2)(G): father-in-law or mother-in-law (parent of the spouse)"
    (b2 "in_law_of" "X" "T") [b2 "affinity" "T" "S", b2 "child_of" "S" "X"],
  R "§152(d)(2)(G): son-in-law or daughter-in-law (spouse of a child)"
    (b2 "in_law_of" "X" "T") [b2 "child_of" "C" "T", b2 "affinity" "C" "X"],
  R "§152(d)(2)(G): brother-in-law or sister-in-law (sibling of the spouse)"
    (b2 "in_law_of" "X" "T") [b2 "affinity" "T" "S", b2 "sibling_of" "S" "X"],
  R "§152(d)(2)(G): brother-in-law or sister-in-law (spouse of a sibling)"
    (b2 "in_law_of" "X" "T") [b2 "sibling_of" "T" "Z", b2 "affinity" "Z" "X"],
  R "§2(a)(1)(B): a son or daughter" (b2 "child_or_stepchild" "C" "P") [b2 "child_of" "C" "P"],
  R "§2(a)(1)(B): a stepson or stepdaughter" (b2 "child_or_stepchild" "C" "P") [b2 "stepchild_of" "C" "P"],
  R "§152(c)(3): a descendant is younger than the taxpayer (when no dates are given)"
    (b2 "younger" "X" "Y") [b2 "age_unknown" "X" "Y", b2 "descendant_of" "X" "Y"]
]

/-- Joint returns. -/
def stage1 : List Rule := [
  R "§1(a)(1), §2(a)(2)(B): a joint return is made by spouses, neither a nonresident alien"
    (u "joint_return" "A") [u "claimed_joint" "A", u "no_joint_barred" "A"],
  R "§152(c)(1)(E): filed a joint return other than only for a claim of refund"
    (u "joint_return_not_refund_only" "A") [u "joint_return" "A"] [u "refund_only" "A"]
]

/-- Qualifying child (§152(c)). -/
def stage2 : List Rule := [
  R "§152(c)(2)(A): a child of the taxpayer or a descendant of such a child"
    (b2 "qc_rel" "X" "T") [b2 "descendant_of" "X" "T"],
  R "§152(c)(2)(B): a brother, sister, stepbrother or stepsister"
    (b2 "qc_rel" "X" "T") [b2 "sibling_of" "X" "T"],
  R "§152(c)(2)(B): a brother, sister, stepbrother or stepsister"
    (b2 "qc_rel" "X" "T") [b2 "step_sibling_of" "X" "T"],
  R "§152(c)(2)(B): a descendant of a brother, sister, stepbrother or stepsister"
    (b2 "qc_rel" "X" "T") [b2 "descendant_of_sibling" "X" "T"],
  R "§152(c)(2)(B): a descendant of a brother or sister (niece or nephew)"
    (b2 "qc_rel" "X" "T") [b2 "niece_nephew_of" "X" "T"],
  R "§152(c)(1): qualifying child (relationship, same abode more than half the year, age, no joint return)"
    (b2 "qualifying_child" "X" "T")
    [b2 "qc_rel" "X" "T", b2 "abode_over_half" "X" "T", b2 "younger" "X" "T", u "under25" "X",
     u "no_joint_return_not_refund_only" "X"],
  R "§152(d)(1)(D): a qualifying child of the taxpayer or of another taxpayer"
    (u "qc_of_any" "X") [b2 "qualifying_child" "X" "Z"],
  R "§152(d)(1)(D): a qualifying child of another taxpayer (stated in the case)"
    (u "qc_of_any" "X") [u "qc_elsewhere" "X"]
]

/-- Qualifying relative (§152(d)) and dependents before §152(b)(1). -/
def stage3 : List Rule := [
  R "§152(d)(2)(A): a child or a descendant of a child" (b2 "qr_ag" "X" "T") [b2 "descendant_of" "X" "T"],
  R "§152(d)(2)(B): a brother, sister, stepbrother or stepsister" (b2 "qr_ag" "X" "T") [b2 "sibling_of" "X" "T"],
  R "§152(d)(2)(B): a brother, sister, stepbrother or stepsister" (b2 "qr_ag" "X" "T") [b2 "step_sibling_of" "X" "T"],
  R "§152(d)(2)(C): the father or mother, or an ancestor of either" (b2 "qr_ag" "X" "T") [b2 "descendant_of" "T" "X"],
  R "§152(d)(2)(D): a stepfather or stepmother" (b2 "qr_ag" "X" "T") [b2 "stepparent_of" "X" "T"],
  R "§152(d)(2)(E): a son or daughter of a brother or sister"
    (b2 "qr_ag" "X" "T") [b2 "sibling_of" "Z" "T", b2 "child_of" "X" "Z"],
  R "§152(d)(2)(E): a son or daughter of a brother or sister" (b2 "qr_ag" "X" "T") [b2 "niece_nephew_of" "X" "T"],
  R "§152(d)(2)(F): a brother or sister of the father or mother"
    (b2 "qr_ag" "X" "T") [b2 "child_of" "T" "P", b2 "sibling_of" "X" "P"],
  R "§152(d)(2)(F): a brother or sister of the father or mother" (b2 "qr_ag" "X" "T") [b2 "aunt_uncle_of" "X" "T"],
  R "§152(d)(2)(G): a son-in-law, daughter-in-law, father-in-law, mother-in-law, brother-in-law or sister-in-law"
    (b2 "qr_ag" "X" "T") [b2 "in_law_of" "X" "T"],
  R "§152(d)(2)(H): same principal place of abode all year and a member of the household (not a spouse during the year)"
    (b2 "qr_h" "X" "T") [b2 "abode_all_year" "X" "T"] [b2 "spouse_at_some_time" "X" "T"],
  R "§152(d)(1)(B), (D): no income (and alive in the year), and not a qualifying child of anyone"
    (u "qr_ok" "X") [u "alive_in_year" "X", u "has_no_income" "X", u "no_qc_of_any" "X"],
  R "§152(d)(1): qualifying relative (relationship in (d)(2)(A)-(G))"
    (b2 "qualifying_relative" "X" "T") [b2 "qr_ag" "X" "T", u "qr_ok" "X"],
  R "§152(d)(1): qualifying relative (relationship in (d)(2)(H))"
    (b2 "qualifying_relative" "X" "T") [b2 "qr_h" "X" "T", u "qr_ok" "X"],
  R "§152(d)(1): qualifying relative by a relationship other than (d)(2)(H)"
    (b2 "qualifying_relative_ag" "X" "T") [b2 "qr_ag" "X" "T", u "qr_ok" "X"],
  R "§152(a)(1), (b)(2): a qualifying child who has not made a joint return"
    (b2 "dep0" "X" "T") [b2 "qualifying_child" "X" "T", u "no_joint_return" "X"],
  R "§152(a)(2), (b)(2): a qualifying relative who has not made a joint return (a qualifying child is not treated as the dependent of his own dependent)"
    (b2 "dep0" "X" "T") [b2 "qualifying_relative" "X" "T", u "no_joint_return" "X", b2 "no_qualifying_child" "T" "X"],
  R "§152(a)(1), (b)(2): a qualifying child who has not made a joint return"
    (b2 "dep0_ag" "X" "T") [b2 "qualifying_child" "X" "T", u "no_joint_return" "X"],
  R "§152(a)(2), (b)(2): a qualifying relative (not only by (d)(2)(H)) who has not made a joint return (a qualifying child is not treated as the dependent of his own dependent)"
    (b2 "dep0_ag" "X" "T") [b2 "qualifying_relative_ag" "X" "T", u "no_joint_return" "X", b2 "no_qualifying_child" "T" "X"],
  R "§152(b)(1): the individual is a dependent of another taxpayer" (u "is_dependent0" "Y") [b2 "dep0" "Y" "Z"],
  R "§152(b)(1): the individual is a dependent of another taxpayer (stated in the case)"
    (u "is_dependent0" "Y") [u "dep_elsewhere" "Y"]
]

/-- Dependents; §7703(b). -/
def stage4 : List Rule := [
  R "§152(a), (b)(1): dependent (a dependent has no dependents)"
    (b2 "dependent" "X" "T") [b2 "dep0" "X" "T", u "no_is_dependent0" "T"],
  R "§2(b)(3)(B): dependent otherwise than only by reason of §152(d)(2)(H)"
    (b2 "dependent_not_only_h" "X" "T") [b2 "dep0_ag" "X" "T", u "no_is_dependent0" "T"],
  R "§63(c)(5), §151(d)(2): a deduction under §151 is allowable to another taxpayer"
    (u "claimed_by_other" "X") [b2 "dependent" "X" "Z"],
  R "§63(c)(5), §151(d)(2): a deduction under §151 is allowable to another taxpayer (stated in the case)"
    (u "claimed_by_other" "X") [u "dep_elsewhere" "X"],
  R "§7703(b)(1)-(3): married, separate return, home maintained for a dependent child, spouse not a member of the household in the last 6 months"
    (u "treated_unmarried_7703b" "A")
    [atom "applies_7703b", u "married_a" "A", u "no_joint_return" "A", b2 "child_or_stepchild" "C" "A",
     b2 "dependent" "C" "A", b2 "maintains_home_over_half" "A" "C"] [u "spouse_in_household_last6" "A"]
]

/-- Married, spouse, surviving spouse (§2(a)). -/
def stage5 : List Rule := [
  R "§7703(a), (b): married (and not treated as unmarried under (b))"
    (u "married" "A") [u "married_a" "A", u "no_treated_unmarried_7703b" "A"],
  R "§7703(a): spouse" (b2 "spouse" "A" "B") [b2 "married_to" "A" "B", u "married" "A"],
  R "§2(a)(1)(A): the spouse died during one of the two years immediately preceding the taxable year"
    (b3 "widowed_recently" "A" "B" "D") [b3 "spouse_died" "A" "B" "D", u "preceding_year" "D"],
  R "§2(a)(1)(B): maintains a household that is, for the taxable year, the principal place of abode of a dependent son, stepson, daughter or stepdaughter"
    (u "maintains_for_child" "A") [b2 "child_or_stepchild" "C" "A", b2 "dependent" "C" "A", b2 "maintains_home_all_year" "A" "C"],
  R "§2(a)(1), (a)(2): surviving spouse (not remarried; a joint return could have been made in the year of death)"
    (u "surviving_spouse" "A") [b3 "widowed_recently" "A" "B" "D", u "maintains_for_child" "A"]
    [b2 "remarried" "A" "B", b2 "nra_year" "A" "D", b2 "nra_year" "B" "D"],
  R "§2(b)(1)(A)(i)(I)-(II): a child married at the close of the year who made a joint return does not count"
    (u "hoh_child_excluded" "C") [u "married_a" "C", u "joint_return" "C"]
]

/-- Head of household (§2(b)). -/
def stage6 : List Rule := [
  R "§2(b)(1), (b)(2)(A), (C): not married at the close of the taxable year"
    (u "unmarried_hoh" "A") [u "no_married" "A", u "no_considered_married" "A"],
  R "§2(b)(2)(B): considered not married if the spouse is a nonresident alien at some time during the year"
    (u "unmarried_hoh" "A") [u "nra_spouse" "A"],
  R "§2(b)(1)(A)(i): maintains a home that is for more than half the year the abode of a qualifying child"
    (u "hoh_home" "A") [b2 "qualifying_child" "C" "A", b2 "maintains_home_over_half" "A" "C", u "no_hoh_child_excluded" "C"],
  R "§2(b)(1)(A)(ii), (b)(3)(B): maintains a home that is for more than half the year the abode of another dependent"
    (u "hoh_home" "A") [b2 "dependent_not_only_h" "P" "A", b2 "maintains_home_over_half" "A" "P"],
  R "§2(b)(1)(B): maintains a household that is for the taxable year the abode of a dependent father or mother"
    (u "hoh_home" "A") [b2 "child_of" "A" "P", b2 "dependent" "P" "A", b2 "maintains_household_all_year" "A" "P"],
  R "§2(b)(1), (b)(3)(A): head of a household"
    (u "head_of_household" "A")
    [u "individual" "A", u "unmarried_hoh" "A", u "no_surviving_spouse" "A", u "hoh_home" "A"] [u "nra" "A"]
]

/-- Filing status for §1, itemizing. -/
def stage7 : List Rule := [
  R "§1(a)(1): married individual making a single return jointly with the spouse"
    (u "status_1a1" "A") [u "taxpayer" "A", u "individual" "A", u "married" "A", u "joint_return" "A"],
  R "§1(a)(2): surviving spouse" (u "status_1a2" "A") [u "taxpayer" "A", u "individual" "A", u "surviving_spouse" "A"],
  R "§1(b): head of a household" (u "status_1b" "A") [u "taxpayer" "A", u "head_of_household" "A"],
  R "§1(c): unmarried individual (not a surviving spouse or head of household)"
    (u "status_1c" "A") [u "taxpayer" "A", u "individual" "A", u "no_married" "A", u "no_surviving_spouse" "A", u "no_head_of_household" "A"],
  R "§1(d): married individual not making a joint return"
    (u "status_1d" "A") [u "taxpayer" "A", u "individual" "A", u "married" "A", u "no_joint_return" "A", u "no_head_of_household" "A"],
  R "§63(a): elects to itemize" (u "itemizes_return" "A") [u "itemizes" "A"],
  R "§63(a): the spouse on a joint return itemizes"
    (u "itemizes_return" "A") [u "status_1a1" "A", b2 "spouse" "A" "S", u "itemizes" "S"]
]

/-- Standard deduction, additional amounts, exemptions. -/
def stage8 : List Rule := [
  R "§63(b): does not elect to itemize, so takes the standard deduction"
    (u "takes_standard_deduction" "A") [u "taxpayer" "A", u "individual" "A", u "no_itemizes_return" "A"],
  R "§63(c)(6)(A): married filing separately and the individual itemizes, so the standard deduction is zero"
    (u "std_deduction_zero" "A") [u "taxpayer" "A", u "status_1d" "A", u "itemizes" "A"],
  R "§63(c)(6)(A): married filing separately and the spouse itemizes, so the standard deduction is zero"
    (u "std_deduction_zero" "A") [u "taxpayer" "A", u "status_1d" "A", b2 "spouse" "A" "S", u "itemizes" "S"],
  R "§63(c)(6)(B): nonresident alien, so the standard deduction is zero" (u "std_deduction_zero" "A") [u "taxpayer" "A", u "nra" "A"],
  R "§63(c)(6)(D): estate, trust, common trust fund or partnership, so the standard deduction is zero"
    (u "std_deduction_zero" "A") [u "taxpayer" "A", u "estate_trust_partnership" "A"],
  R "§63(c)(2)(A)(i): joint return, basic standard deduction is 200 percent" (u "basic_std_double" "A") [u "status_1a1" "A"],
  R "§63(c)(2)(A)(ii): surviving spouse, basic standard deduction is 200 percent" (u "basic_std_double" "A") [u "status_1a2" "A"],
  R "§63(c)(2)(B): head of household" (u "basic_std_hoh" "A") [u "status_1b" "A"],
  R "§63(c)(2)(C): any other case" (u "basic_std_other" "A") [u "status_1c" "A"],
  R "§63(c)(2)(C): any other case" (u "basic_std_other" "A") [u "status_1d" "A"],
  R "§63(c)(5): a deduction under §151 is allowable to another taxpayer, so the basic standard deduction is limited"
    (u "std_limited_dependent" "A") [u "claimed_by_other" "A"],
  R "§151(b): the taxpayer" (b2 "return_taxpayer" "A" "A") [u "taxpayer" "A", u "individual" "A"],
  R "§151(b), §63(f): on a joint return each spouse is a taxpayer"
    (b2 "return_taxpayer" "A" "S") [u "taxpayer" "A", u "status_1a1" "A", b2 "spouse" "A" "S"],
  R "§63(f)(1)(A): additional amount for the aged taxpayer himself"
    (b2 "aged_amount" "A" "X") [b2 "return_taxpayer" "A" "X", u "aged65" "X"],
  R "§63(f)(2)(A): additional amount for the blind taxpayer himself"
    (b2 "blind_amount" "A" "X") [b2 "return_taxpayer" "A" "X", u "blind" "X"],
  R "§63(f)(1)(B): additional amount for an aged spouse for whom an additional exemption is allowable"
    (b2 "aged_amount" "A" "S") [b2 "exemption_spouse" "A" "S", u "aged65" "S"],
  R "§63(f)(2)(B): additional amount for a blind spouse for whom an additional exemption is allowable"
    (b2 "blind_amount" "A" "S") [b2 "exemption_spouse" "A" "S", u "blind" "S"],
  R "§63(f)(3): not married and not a surviving spouse, so the additional amounts are $750"
    (u "higher_additional" "A") [u "taxpayer" "A", u "individual" "A", u "no_married" "A", u "no_surviving_spouse" "A"],
  R "§151(b): an exemption for the taxpayer" (b2 "exemption_self" "A" "X") [b2 "return_taxpayer" "A" "X"],
  R "§151(b): an additional exemption for the spouse (no joint return; spouse has no gross income and is not a dependent of another)"
    (b2 "exemption_spouse" "A" "S")
    [u "taxpayer" "A", b2 "spouse" "A" "S", u "no_joint_return" "A", u "has_no_income" "S", u "no_claimed_by_other" "S"],
  R "§151(c): an exemption for each dependent" (b2 "exemption_dependent" "X" "A") [u "taxpayer" "A", b2 "dependent" "X" "A", u "individual" "A"],
  R "§151(c): an exemption for each dependent of the spouse on a joint return"
    (b2 "exemption_dependent" "X" "A") [u "taxpayer" "A", u "status_1a1" "A", b2 "spouse" "A" "S", b2 "dependent" "X" "S"],
  R "§151(d)(2): a deduction under §151 is allowable to another taxpayer, so this individual's exemption amount is zero"
    (u "exemption_amount_zero" "X") [u "claimed_by_other" "X"]
]

/-- Employment (§3306(c)). -/
def emp0 : List Rule := [
  R "§3306(c)(A): service performed by an employee for the person employing him within the United States"
    (u "employment_core" "P") [u "svc_in_us" "P"],
  R "§3306(c)(B): service outside the United States by a citizen as an employee of an American employer"
    (u "employment_core" "P") [u "svc_abroad" "P", u "emp_us_citizen" "P", u "american_employer" "P"],
  R "§3306(c)(1)(A): agricultural labor, but the employer did not pay $20,000 cash or employ 5 or more people on 10 days"
    (u "excepted" "P") [u "svc_agri" "P"] [u "ag_cash_20k" "P", u "ag_days" "P"],
  R "§3306(c)(1)(B): agricultural labor performed by an alien admitted to perform agricultural labor"
    (u "excepted" "P") [u "svc_agri" "P", u "emp_h2a_alien" "P"],
  R "§3306(c)(2): domestic service, but the person did not pay $1,000 cash remuneration for it"
    (u "excepted" "P") [u "svc_domestic" "P"] [u "dom_cash_1000" "P"],
  R "§3306(c)(5)(A): service in the employ of his spouse" (u "excepted" "P") [u "emp_spouse_of_employer" "P"],
  R "§3306(c)(5)(A): service in the employ of his son or daughter" (u "excepted" "P") [u "emp_parent_of_employer" "P"],
  R "§3306(c)(5)(B): service by a child under 21 in the employ of his father or mother"
    (u "excepted" "P") [u "emp_child_of_employer" "P", u "emp_under_21" "P"],
  R "§3306(c)(6): service in the employ of the United States Government"
    (u "excepted" "P") [uc "employer_type" "P" "us_government"],
  R "§3306(c)(7): service in the employ of a State or political subdivision"
    (u "excepted" "P") [uc "employer_type" "P" "state"],
  R "§3306(c)(10)(A)(i): service by a student enrolled and regularly attending classes, in the employ of the school"
    (u "excepted" "P") [uc "employer_type" "P" "school", u "emp_student" "P"],
  R "§3306(c)(10)(A)(ii): service by the spouse of such a student, in the employ of the school"
    (u "excepted" "P") [uc "employer_type" "P" "school", u "emp_student_spouse" "P"],
  R "§3306(c)(10)(B): service by a patient in the employ of a hospital"
    (u "excepted" "P") [uc "employer_type" "P" "hospital", u "emp_patient" "P"],
  R "§3306(c)(11): service in the employ of a foreign government"
    (u "excepted" "P") [uc "employer_type" "P" "foreign_government"],
  R "§3306(c)(13): service as a student nurse in the employ of a hospital"
    (u "excepted" "P") [uc "employer_type" "P" "hospital", u "emp_student_nurse" "P"],
  R "§3306(c)(13): service as a student nurse in the employ of a nurses' training school"
    (u "excepted" "P") [uc "employer_type" "P" "nurses_training_school", u "emp_student_nurse" "P"],
  R "§3306(c)(16): service in the employ of an international organization"
    (u "excepted" "P") [uc "employer_type" "P" "international_organization"],
  R "§3306(c)(21): service performed by a person committed to a penal institution"
    (u "excepted" "P") [u "emp_penal" "P"]
]

/-- Employment and wage exclusions (§3306(b)). -/
def emp1 : List Rule := [
  R "§3306(c): employment" (u "employment" "P") [u "employment_core" "P", u "no_excepted" "P"],
  R "§3306(b)(2)(A): payment under a plan on account of sickness or accident disability"
    (u "wage_excluded" "P") [u "plan_sickness" "P", u "plan_general" "P"],
  R "§3306(b)(2)(C): payment under a plan on account of death"
    (u "wage_excluded" "P") [u "plan_death" "P", u "plan_general" "P"],
  R "§3306(b)(7): non-cash remuneration for service not in the course of the employer's trade or business"
    (u "wage_excluded" "P") [u "non_cash" "P", u "outside_business_course" "P"],
  R "§3306(b)(10): payment under a plan on termination because of death or disability retirement (not one that would have been paid anyway)"
    (u "wage_excluded" "P") [u "term_death_or_disability" "P", u "plan_general" "P"] [u "paid_anyway" "P"],
  R "§3306(b)(11): remuneration for agricultural labor paid in a medium other than cash"
    (u "wage_excluded" "P") [u "svc_agri" "P", u "non_cash" "P"],
  R "§3306(b)(15): payment to a survivor or the estate after the calendar year in which the employee died"
    (u "wage_excluded" "P") [u "survivor_payment" "P", u "after_death_year" "P"]
]

def emp2 : List Rule := [
  R "§3306(b): remuneration for employment that no exclusion in (b)(2)-(15) removes (the $7,000 base of (b)(1) is applied in the amount)"
    (u "wage_candidate" "P") [u "employment" "P", u "no_wage_excluded" "P"]
]

/-- Employer (§3306(a)) and who owes the §3301 tax. -/
def emp3 : List Rule := [
  R "§3306(a)(1)(A): paid wages of $1,500 or more in the calendar year or the preceding one"
    (u "employer_general" "E") [b2 "wages_1500" "E" "Yr", u "tax_or_prior_year" "Yr"],
  R "§3306(a)(1)(B): on each of some 10 days in different weeks in the calendar year or the preceding one, employed at least one individual"
    (u "employer_general" "E") [b2 "ten_days" "E" "Yr", u "tax_or_prior_year" "Yr"],
  R "§3306(a)(2)(A): paid wages of $20,000 or more for agricultural labor in the calendar year or the preceding one"
    (u "employer_agri" "E") [b2 "ag_wages_20000" "E" "Yr", u "tax_or_prior_year" "Yr"],
  R "§3306(a)(2)(B): on each of some 10 days in different weeks, employed at least 5 individuals in agricultural labor"
    (u "employer_agri" "E") [b2 "ag_ten_days" "E" "Yr", u "tax_or_prior_year" "Yr"],
  R "§3306(a)(3): paid wages in cash of $1,000 or more for domestic service in the calendar year or the preceding one"
    (u "employer_domestic" "E") [b2 "dom_wages_1000" "E" "Yr", u "tax_or_prior_year" "Yr"],
  R "§3301, §3306(a)(1): an employer" (u "employer" "E") [u "employer_general" "E"],
  R "§3301, §3306(a)(2): an employer" (u "employer" "E") [u "employer_agri" "E"],
  R "§3301, §3306(a)(3): an employer" (u "employer" "E") [u "employer_domestic" "E"],
  R "§3301, §3306(a)(1), (4): wages paid in the year by an employer under (1) (the §3301 base)"
    (u "taxable_wage" "P")
    [u "wage_candidate" "P", b2 "pay_employer" "P" "E", b2 "pay_year" "P" "Yr", u "tax_year" "Yr", u "employer_general" "E"],
  R "§3301, §3306(a)(2), (4): wages paid in the year by an employer under (2) (the §3301 base)"
    (u "taxable_wage" "P")
    [u "wage_candidate" "P", b2 "pay_employer" "P" "E", b2 "pay_year" "P" "Yr", u "tax_year" "Yr", u "employer_agri" "E"],
  R "§3301, §3306(a)(3): domestic service wages paid in the year by an employer under (3) (the §3301 base)"
    (u "taxable_wage" "P")
    [u "wage_candidate" "P", u "svc_domestic" "P", b2 "pay_employer" "P" "E", b2 "pay_year" "P" "Yr", u "tax_year" "Yr",
     u "employer_domestic" "E"]
]

inductive Dom where
  | persons | pairs | pays

structure Acc where
  facts : List Fact
  derived : List Fact
  persons : List String
  pays : List String

def Acc.tuples (a : Acc) : Dom → List (List String)
  | .persons => a.persons.map (fun x => [x])
  | .pairs => a.persons.flatMap (fun x => (a.persons.filter (· != x)).map (fun y => [x, y]))
  | .pays => a.pays.map (fun x => [x])

/-- Run one stratum's rules (earlier strata are already settled, so their conclusions are
fed in as known facts), then give later strata the complement of the listed predicates as
given facts (`no_P x` when `P x` was not derived). -/
def runStage (a : Acc) (rs : List Rule) (comps : List (String × Dom)) : Acc :=
  let known := a.facts ++ a.derived
  let res := saturate known rs
  let all := res.db.map (·.1)
  let newDerived := all.drop known.length
  let cs := comps.flatMap (fun pd =>
    (a.tuples pd.2).filterMap (fun args =>
      if all.contains (fact pd.1 args) then none else some (fact ("no_" ++ pd.1) args)))
  { a with facts := a.facts ++ cs, derived := a.derived ++ newDerived }

def strata : List (List Rule × List (String × Dom)) := [
  (stage0, [("joint_barred", .persons), ("considered_married", .persons)]),
  (stage1, [("joint_return", .persons), ("joint_return_not_refund_only", .persons)]),
  (stage2, [("qc_of_any", .persons), ("qualifying_child", .pairs)]),
  (stage3, [("is_dependent0", .persons)]),
  (stage4, [("treated_unmarried_7703b", .persons), ("claimed_by_other", .persons)]),
  (stage5, [("married", .persons), ("surviving_spouse", .persons), ("hoh_child_excluded", .persons)]),
  (stage6, [("head_of_household", .persons)]),
  (stage7, [("itemizes_return", .persons)]),
  (stage8, []),
  (emp0, [("excepted", .pays)]),
  (emp1, [("wage_excluded", .pays)]),
  (emp2, [])]

def allRules : List Rule := (strata.flatMap (·.1)) ++ emp3

def encodeCase (cs : Case) : Except String (List Fact) := do
  let base := (← baseFacts cs).eraseDups
  let a0 : Acc := { facts := base, derived := [], persons := cs.names, pays := cs.pays.map (·.id) }
  let a := strata.foldl (fun a s => runStage a s.1 s.2) a0
  let cand := fun id => a.derived.contains (fact "wage_candidate" [id])
  pure (a.facts ++ employerFacts cs cand)

end Law

namespace Law

/-! ## Plain-English templates -/

def baseTemplates : Templates := [
  ("tax_year", "$1 is the taxable year (a calendar year)"),
  ("taxpayer", "$1 is the taxpayer"),
  ("tax_or_prior_year", "$1 is the calendar year or the preceding calendar year"),
  ("preceding_year", "$1 is one of the two years immediately preceding the taxable year"),
  ("applies_7703b", "§7703(b) is applied to provisions that refer to §7703"),
  ("person", "$1 is a person in the case"),
  ("individual", "$1 is an individual"),
  ("estate_trust_partnership", "$1 is an estate, trust, common trust fund or partnership"),
  ("alive_in_year", "$1 was alive at some time in the taxable year"),
  ("blind", "$1 is blind at the close of the taxable year"),
  ("itemizes", "$1 elects to itemize deductions"),
  ("refund_only", "$1's joint return was filed only to claim a refund"),
  ("nra", "$1 is a nonresident alien at some time in the taxable year"),
  ("nra_year", "$1 is a nonresident alien at some time in $2"),
  ("has_no_income", "$1 has no income for the calendar year"),
  ("dep_elsewhere", "a deduction under §151 is allowable for $1 to another taxpayer (stated in the case)"),
  ("qc_elsewhere", "$1 is a qualifying child of another taxpayer (stated in the case)"),
  ("under25", "$1 is less than 25 years old at the end of the taxable year"),
  ("aged65", "$1 has attained age 65 before the close of the taxable year"),
  ("died_by_close", "$1 died on or before the close of the taxable year"),
  ("died_in_year", "$1 died during the taxable year"),
  ("claimed_joint", "$1 and the spouse made a joint return (as stated in the case)"),
  ("spouse_in_household_last6", "the spouse of $1 was a member of the household in the last 6 months of the year"),
  ("distinct", "$1 and $2 are different people"),
  ("younger", "$1 is younger than $2"),
  ("age_unknown", "the ages of $1 and $2 are not both given"),
  ("abode_over_half", "$1 and $2 have the same principal place of abode for more than half the taxable year"),
  ("abode_all_year", "$1 and $2 have the same principal place of abode on every day of the taxable year on which both were alive"),
  ("maintains_home_over_half", "$1 maintains as his home a household that is for more than half the year the abode of $2"),
  ("maintains_home_all_year", "$1 maintains as his home a household that is for the whole year the abode of $2"),
  ("maintains_household_all_year", "$1 maintains a household that is for the whole year the abode of $2"),
  ("wed_by_close", "$1 and $2 were married on or before the close of the taxable year"),
  ("decreed_by_close", "a decree of divorce or separate maintenance between $1 and $2 was made on or before the close of the year"),
  ("affinity", "$1 and $2 are spouses (marriage not ended by divorce)"),
  ("spouse_at_some_time", "$1 and $2 were spouses at some time in the taxable year (without regard to §7703)"),
  ("wed_by_death", "$1 and $2 were married when $2 died in the taxable year"),
  ("decreed_by_death", "a decree of divorce or separate maintenance between $1 and $2 preceded $2's death"),
  ("spouse_died", "$2, the spouse of $1, died in $3"),
  ("remarried", "$1 remarried after the death of $2, before the close of the taxable year"),
  ("child_of", "$1 is a child of $2"),
  ("stepchild_of", "$1 is a stepchild of $2"),
  ("sibling_of", "$1 is a brother or sister of $2"),
  ("step_sibling_of", "$1 is a stepbrother or stepsister of $2"),
  ("descendant_of", "$1 is a descendant of $2"),
  ("niece_nephew_of", "$1 is a son or daughter of a brother or sister of $2"),
  ("aunt_uncle_of", "$1 is a brother or sister of a parent of $2"),
  ("in_law_of", "$1 is an in-law (son-, daughter-, father-, mother-, brother- or sister-in-law) of $2"),
  ("payment", "$1 is a payment of remuneration"),
  ("pay_employer", "payment $1 was made by $2"),
  ("pay_employee", "payment $1 was made to $2"),
  ("pay_year", "payment $1 was paid in $2"),
  ("svc_general", "payment $1 is for service that is not agricultural labor or domestic service"),
  ("svc_agri", "payment $1 is for agricultural labor"),
  ("svc_domestic", "payment $1 is for domestic service in a private home, local college club or local chapter of a college fraternity or sorority"),
  ("cash", "payment $1 is in cash"),
  ("non_cash", "payment $1 is in a medium other than cash"),
  ("outside_business_course", "payment $1 is for service not in the course of the employer's trade or business"),
  ("svc_in_us", "payment $1 is for service within the United States"),
  ("svc_abroad", "payment $1 is for service outside the United States (not in a contiguous country with an agreement)"),
  ("american_employer", "the employer of payment $1 is an American employer"),
  ("employer_type", "the employer of payment $1 is: $2"),
  ("plan_general", "payment $1 is under a plan for the employer's employees generally"),
  ("plan_sickness", "payment $1 is on account of sickness or accident disability"),
  ("plan_death", "payment $1 is on account of death"),
  ("term_death_or_disability", "payment $1 is made on termination of employment because of death or retirement for disability"),
  ("paid_anyway", "payment $1 would have been paid even without the termination"),
  ("survivor_payment", "payment $1 is to a survivor or the estate of a former employee"),
  ("after_death_year", "payment $1 was made after the calendar year in which the employee died"),
  ("emp_us_citizen", "the employee paid in $1 is a citizen of the United States"),
  ("emp_h2a_alien", "the employee paid in $1 is an alien admitted to perform agricultural labor"),
  ("emp_student", "the employee paid in $1 is a student enrolled and regularly attending classes at the employing school"),
  ("emp_student_spouse", "the employee paid in $1 is the spouse of such a student"),
  ("emp_patient", "the employee paid in $1 is a patient of the employing hospital"),
  ("emp_student_nurse", "the employee paid in $1 is a student nurse enrolled and regularly attending classes"),
  ("emp_penal", "the employee paid in $1 was committed to a penal institution when the service was performed"),
  ("emp_spouse_of_employer", "the employee paid in $1 is the spouse of the employer"),
  ("emp_child_of_employer", "the employee paid in $1 is a child of the employer"),
  ("emp_parent_of_employer", "the employee paid in $1 is a parent of the employer"),
  ("emp_under_21", "the employee paid in $1 is under 21 when the service is performed"),
  ("ag_cash_20k", "the employer of payment $1 paid cash remuneration of 20,000 dollars or more for agricultural labor in the year or the preceding year"),
  ("ag_days", "the employer of payment $1 employed 5 or more people in agricultural labor on each of some 10 days in different weeks"),
  ("dom_cash_1000", "the employer of payment $1 paid cash remuneration of 1,000 dollars or more for domestic service in the year or the preceding year"),
  ("wages_1500", "$1 paid wages (other than domestic) of 1,500 dollars or more in $2"),
  ("ag_wages_20000", "$1 paid wages of 20,000 dollars or more for agricultural labor in $2"),
  ("dom_wages_1000", "$1 paid wages in cash of 1,000 dollars or more for domestic service in $2"),
  ("ten_days", "$1 employed at least one individual on each of some 10 days in different calendar weeks in $2"),
  ("ag_ten_days", "$1 employed at least 5 individuals in agricultural labor on each of some 10 days in different calendar weeks in $2")
]

def derivedTemplates : Templates := [
  ("married_to", "$1 is married to $2 (§7703(a))"),
  ("married_a", "$1 is married under §7703(a)"),
  ("nra_spouse", "the spouse of $1 is a nonresident alien at some time in the taxable year"),
  ("considered_married", "$1 is considered married because the spouse died during the taxable year"),
  ("joint_barred", "no joint return may be made by $1 (a nonresident alien is involved)"),
  ("stepparent_of", "$1 is a stepfather or stepmother of $2"),
  ("descendant_of_sibling", "$1 is a descendant of a brother, sister, stepbrother or stepsister of $2"),
  ("child_or_stepchild", "$1 is a son, stepson, daughter or stepdaughter of $2"),
  ("joint_return", "$1 made a joint return with the spouse"),
  ("joint_return_not_refund_only", "$1 filed a joint return other than only for a claim of refund"),
  ("qc_rel", "$1 bears a relationship to $2 described in §152(c)(2)"),
  ("qualifying_child", "$1 is a qualifying child of $2 (§152(c))"),
  ("qc_of_any", "$1 is a qualifying child of some taxpayer"),
  ("qr_ag", "$1 bears a relationship to $2 described in §152(d)(2)(A)-(G)"),
  ("qr_h", "$1 bears a relationship to $2 described in §152(d)(2)(H) (member of the household)"),
  ("qr_ok", "$1 was alive in the year, has no income and is not a qualifying child of anyone (§152(d)(1)(B), (D))"),
  ("qualifying_relative", "$1 is a qualifying relative of $2 (§152(d))"),
  ("qualifying_relative_ag", "$1 is a qualifying relative of $2 by a relationship other than (d)(2)(H)"),
  ("dep0", "$1 is a dependent of $2, before the rule that a dependent has no dependents"),
  ("dep0_ag", "$1 is a dependent of $2 other than only by reason of §152(d)(2)(H), before §152(b)(1)"),
  ("is_dependent0", "$1 is a dependent of another taxpayer"),
  ("dependent", "$1 is a dependent of $2 (§152)"),
  ("dependent_not_only_h", "$1 is a dependent of $2 otherwise than only by reason of §152(d)(2)(H)"),
  ("claimed_by_other", "a deduction under §151 is allowable to another taxpayer for $1"),
  ("treated_unmarried_7703b", "$1 is not considered married by reason of §7703(b)"),
  ("married", "$1 is married (§7703)"),
  ("spouse", "$2 is the spouse of $1 (§7703)"),
  ("widowed_recently", "the spouse $2 of $1 died in $3, one of the two preceding years"),
  ("maintains_for_child", "$1 maintains a household that is the abode of a dependent son, stepson, daughter or stepdaughter for the taxable year"),
  ("surviving_spouse", "$1 is a surviving spouse (§2(a))"),
  ("hoh_child_excluded", "$1 is a married child who made a joint return, so is not counted for §2(b)(1)(A)(i)"),
  ("unmarried_hoh", "$1 is not married at the close of the taxable year, for §2(b)"),
  ("hoh_home", "$1 maintains a home for a person who qualifies under §2(b)(1)(A) or (B)"),
  ("head_of_household", "$1 is a head of a household (§2(b))"),
  ("status_1a1", "§1(a)(1) applies to $1 (married individual filing jointly)"),
  ("status_1a2", "§1(a)(2) applies to $1 (surviving spouse)"),
  ("status_1b", "§1(b) applies to $1 (head of household)"),
  ("status_1c", "§1(c) applies to $1 (unmarried individual)"),
  ("status_1d", "§1(d) applies to $1 (married individual filing a separate return)"),
  ("itemizes_return", "$1's return itemizes deductions"),
  ("takes_standard_deduction", "$1 takes the standard deduction"),
  ("std_deduction_zero", "$1's standard deduction is zero"),
  ("basic_std_double", "$1's basic standard deduction is 200 percent of the §63(c)(2)(C) amount"),
  ("basic_std_hoh", "$1's basic standard deduction is the §63(c)(2)(B) amount"),
  ("basic_std_other", "$1's basic standard deduction is the §63(c)(2)(C) amount"),
  ("std_limited_dependent", "$1's basic standard deduction is limited by §63(c)(5)"),
  ("return_taxpayer", "$2 is a taxpayer on $1's return"),
  ("aged_amount", "$1's return has an additional standard deduction amount for the aged $2"),
  ("blind_amount", "$1's return has an additional standard deduction amount for the blind $2"),
  ("higher_additional", "$1's additional amounts are 750 dollars (§63(f)(3))"),
  ("exemption_self", "$1's return has an exemption for $2 as a taxpayer"),
  ("exemption_spouse", "$1 has an additional exemption for the spouse $2"),
  ("exemption_dependent", "$2 has an exemption for the dependent $1"),
  ("exemption_amount_zero", "$1's own exemption amount is zero (§151(d)(2))"),
  ("employment_core", "payment $1 is for service of the kind in §3306(c)(A) or (B)"),
  ("excepted", "payment $1 is for service that §3306(c) excepts from employment"),
  ("employment", "payment $1 is for employment (§3306(c))"),
  ("wage_excluded", "payment $1 is excluded from wages by §3306(b)(2)-(15)"),
  ("wage_candidate", "payment $1 is remuneration for employment that counts toward the 7,000 dollars base"),
  ("employer_general", "$1 is an employer under §3306(a)(1)"),
  ("employer_agri", "$1 is an employer under §3306(a)(2) (agricultural labor)"),
  ("employer_domestic", "$1 is an employer under §3306(a)(3) (domestic service)"),
  ("employer", "$1 is an employer (§3306(a))"),
  ("taxable_wage", "payment $1 is wages on which the §3301 tax is imposed")
]

def complemented : List String :=
  ["joint_barred", "considered_married", "joint_return", "joint_return_not_refund_only", "qc_of_any", "qualifying_child", "is_dependent0",
   "treated_unmarried_7703b", "claimed_by_other", "married", "surviving_spouse", "hoh_child_excluded",
   "head_of_household", "itemizes_return", "excepted", "wage_excluded"]

def allTemplates : Templates :=
  baseTemplates ++ derivedTemplates ++
  complemented.map (fun p =>
    ("no_" ++ p, "it is not the case that " ++
      (((baseTemplates ++ derivedTemplates).find? (fun t => t.1 == p)).map (·.2)).getD p))

/-! ## The amount -/

def holds (d : List Fact) (p : String) (args : List String) : Bool := d.contains (fact p args)

def seconds (d : List Fact) (p a : String) : List String :=
  (d.filter (fun f => f.pred == p && f.args.head? == some a)).filterMap (fun f => f.args[1]?)

structure Bracket where
  upper : Option Int
  baseCents : Int
  rate : Int
  lower : Int
  label : String

def scheduleFor : String → List Bracket
  | "a" => [⟨some 36900, 0, 150, 0, "(i)"⟩, ⟨some 89150, 553500, 280, 36900, "(ii)"⟩,
            ⟨some 140000, 2016500, 310, 89150, "(iii)"⟩, ⟨some 250000, 3592850, 360, 140000, "(iv)"⟩,
            ⟨none, 7552850, 396, 250000, "(v)"⟩]
  | "b" => [⟨some 29600, 0, 150, 0, "(i)"⟩, ⟨some 76400, 444000, 280, 29600, "(ii)"⟩,
            ⟨some 127500, 1754400, 310, 76400, "(iii)"⟩, ⟨some 250000, 3338500, 360, 127500, "(iv)"⟩,
            ⟨none, 7748500, 396, 250000, "(v)"⟩]
  | "c" => [⟨some 22100, 0, 150, 0, "(i)"⟩, ⟨some 53500, 331500, 280, 22100, "(ii)"⟩,
            ⟨some 115000, 1210700, 310, 53500, "(iii)"⟩, ⟨some 250000, 3117200, 360, 115000, "(iv)"⟩,
            ⟨none, 7977200, 396, 250000, "(v)"⟩]
  | _ => [⟨some 18450, 0, 150, 0, "(i)"⟩, ⟨some 44575, 276750, 280, 18450, "(ii)"⟩,
          ⟨some 70000, 1008250, 310, 44575, "(iii)"⟩, ⟨some 125000, 1796425, 360, 70000, "(iv)"⟩,
          ⟨none, 3776425, 396, 125000, "(v)"⟩]

def ratePct (r : Int) : String := if r % 10 == 0 then toString (r / 10) else s!"{r / 10}.{r % 10}"

def bracketTax (sched : String) (ti : Int) : Int × String :=
  let bs := scheduleFor sched
  let b := (bs.find? (fun b => match b.upper with | some u => decide (ti ≤ dollars u) | none => true)).getD
    ⟨none, 0, 150, 0, "(i)"⟩
  let t := b.baseCents * (SCALE / 100) + (ti - dollars b.lower) * b.rate / 1000
  let letter := if sched == "a" then "(a)" else if sched == "b" then "(b)" else if sched == "c" then "(c)" else "(d)"
  (t, s!"§1{letter}{b.label}: {fmt (b.baseCents * (SCALE / 100))} plus {ratePct b.rate}% of the excess of {fmt ti} over {fmt (dollars b.lower)} = {fmt t}")

def applicableAmount (sched : String) : Int :=
  if sched == "a" then dollars 300000 else if sched == "b" then dollars 275000
  else if sched == "c" then dollars 250000 else dollars 150000

def incomeTax (cs : Case) (d : List Fact) : Except String (Int × List String) := do
  let t := cs.taxpayer
  let tp ← (match cs.person? t with | some p => pure p | none => throw "taxpayer missing")
  if !holds d "individual" [t] then
    return (0, [s!"§1 imposes tax on individuals; {t} is not an individual, so no §1 tax: {fmt 0}"])
  let (sched, label) ←
    (if holds d "status_1a1" [t] then pure ("a", "§1(a)(1): married individual making a joint return")
     else if holds d "status_1a2" [t] then pure ("a", "§1(a)(2): surviving spouse")
     else if holds d "status_1b" [t] then pure ("b", "§1(b): head of household")
     else if holds d "status_1c" [t] then pure ("c", "§1(c): unmarried individual")
     else if holds d "status_1d" [t] then pure ("d", "§1(d): married individual not making a joint return")
     else throw s!"no §1 rate schedule applies to {t}")
  let special := decide (2018 ≤ cs.year) && decide (cs.year ≤ 2025)
  let rtp := seconds d "return_taxpayer" t
  let ppl := rtp.filterMap cs.person?
  let gross := ppl.foldl (fun acc p => acc + p.gross) 0
  let agi := ppl.foldl (fun acc p => acc + p.agi.getD (p.gross - p.atl)) 0
  let mut L : List String := [s!"{label}; rate schedule §1{if sched == "a" then "(a)" else if sched == "b" then "(b)" else if sched == "c" then "(c)" else "(d)"}"]
  if ppl.length > 1 then
    L := L ++ [s!"joint return: income of {", ".intercalate (ppl.map (·.name))}"]
  L := L ++ [s!"gross income = {fmt gross}; adjusted gross income = {fmt agi}"]
  -- exemptions (§151)
  let selfs := (seconds d "exemption_self" t).filter (fun x => !holds d "exemption_amount_zero" [x])
  let spouses := seconds d "exemption_spouse" t
  let deps := (d.filter (fun f => f.pred == "exemption_dependent" && f.args[1]? == some t)).length
  let nEx : Int := selfs.length + spouses.length + deps
  let baseEx := if special then 0 else dollars 2000
  let appl := applicableAmount sched
  let stepU := (if sched == "d" then dollars 1250 else dollars 2500)
  let excess := agi - appl
  let k := if excess > 0 then (excess + stepU - 1) / stepU else 0
  let pct := min 100 (2 * k)
  let exAmt := baseEx * (100 - pct) / 100
  L := L ++ [s!"§151(d): exemption amount = {fmt baseEx}{if special then " (taxable year 2018 through 2025, §151(d)(5))" else " (§151(d)(1))"}"]
  if excess > 0 && baseEx > 0 then
    L := L ++ [s!"§151(d)(3): AGI exceeds the §68(b) applicable amount {fmt appl} by {fmt excess}; {k} step(s) of {fmt stepU}, so the exemption amount is reduced by {pct}% to {fmt exAmt}"]
  let zeroSelfs := (seconds d "exemption_self" t).filter (fun x => holds d "exemption_amount_zero" [x])
  if !zeroSelfs.isEmpty then
    L := L ++ [s!"§151(d)(2): exemption amount is zero for {zeroSelfs} (a deduction under §151 is allowable to another taxpayer)"]
  let totalEx := nEx * exAmt
  L := L ++ [s!"§151(b), (c): exemptions = {selfs.length} taxpayer(s) + {spouses.length} spouse + {deps} dependent(s) = {nEx} × {fmt exAmt} = {fmt totalEx}"]
  -- deductions
  let itemizing := holds d "itemizes_return" [t]
  let mut ti : Int := 0
  if itemizing then
    let itemTotal := ppl.foldl (fun acc p => acc + p.itemized) 0
    L := L ++ [s!"§63(a), (d): itemized deductions = {fmt itemTotal} (the taxpayer elects to itemize; no standard deduction)"]
    let mut allowed := itemTotal
    if special then
      L := L ++ [s!"§68(f): §68 does not apply to taxable years 2018 through 2025, so itemized deductions are not reduced"]
    else
      let ex68 := agi - appl
      if ex68 > 0 then
        let r1 := ex68 * 3 / 100
        let r2 := itemTotal * 80 / 100
        let red := min r1 r2
        allowed := itemTotal - red
        L := L ++ [s!"§68(a): AGI exceeds the applicable amount {fmt appl} by {fmt ex68}; reduction = lesser of 3% of the excess ({fmt r1}) and 80% of itemized deductions ({fmt r2}) = {fmt red}; allowed itemized deductions = {fmt allowed}"]
      else
        L := L ++ [s!"§68(a): AGI does not exceed the applicable amount {fmt appl}, so itemized deductions are not reduced"]
    ti := max 0 (agi - allowed - totalEx)
    L := L ++ [s!"§63(a): taxable income = max 0 ({fmt agi} - {fmt allowed} - {fmt totalEx}) = {fmt ti}"]
  else
    let stdZero := holds d "std_deduction_zero" [t]
    let cAmt := if special then dollars 12000 else dollars 3000
    let bAmt := if special then dollars 18000 else dollars 4400
    let basic0 := if holds d "basic_std_double" [t] then 2 * cAmt else if holds d "basic_std_hoh" [t] then bAmt else cAmt
    let how := if holds d "basic_std_double" [t] then s!"§63(c)(2)(A): 200% × {fmt cAmt}"
      else if holds d "basic_std_hoh" [t] then "§63(c)(2)(B): head of household"
      else "§63(c)(2)(C): any other case"
    let earned := (cs.person? t).bind (·.earned) |>.getD tp.gross
    let basic := if holds d "std_limited_dependent" [t] then min basic0 (max (dollars 500) (dollars 250 + earned)) else basic0
    let nAged := (seconds d "aged_amount" t).length
    let nBlind := (seconds d "blind_amount" t).length
    let per := if holds d "higher_additional" [t] then dollars 750 else dollars 600
    let addl := (nAged + nBlind : Nat) * per
    let std := if stdZero then 0 else basic + addl
    L := L ++ [s!"§63(c)(7): taxable year {cs.year} {if special then "is" else "is not"} in 2018 through 2025, so the amounts are {fmt cAmt} (§63(c)(2)(C)) and {fmt bAmt} (§63(c)(2)(B))"]
    L := L ++ [s!"{how} = {fmt basic0}"]
    if holds d "std_limited_dependent" [t] then
      L := L ++ [s!"§63(c)(5): a deduction under §151 is allowable to another taxpayer, so the basic standard deduction is at most the greater of $500 and $250 + earned income {fmt earned}: {fmt basic}"]
    L := L ++ [s!"§63(f): additional amounts = ({nAged} aged + {nBlind} blind) × {fmt per} = {fmt addl}"]
    if stdZero then
      L := L ++ [s!"§63(c)(6): the standard deduction is zero in this case"]
    L := L ++ [s!"§63(c)(1): standard deduction = {fmt std}"]
    ti := max 0 (agi - std - totalEx)
    L := L ++ [s!"§63(b): taxable income = max 0 ({fmt agi} - {fmt std} - {fmt totalEx}) = {fmt ti}"]
  let (tax, line) := bracketTax sched ti
  L := L ++ [line]
  pure (tax, L)

def futa (cs : Case) (d : List Fact) : Except String (Int × List String) := do
  let t := cs.taxpayer
  let mine := cs.pays.filter (fun p => p.employer == t && p.year == cs.year)
  if mine.isEmpty then
    return (0, [s!"§3301: {t} paid no remuneration as an employer in {cs.year}: {fmt 0}"])
  let ports := wagePortions cs (fun id => holds d "wage_candidate" [id])
  let mut L : List String := []
  let mut total : Int := 0
  for p in mine do
    let portion := ((ports.find? (fun e => e.1 == p.id)).map (·.2)).getD 0
    let who := if p.count == 1 then p.employee else s!"{p.count} × {p.employee}"
    if !holds d "employment" [p.id] then
      L := L ++ [s!"payment {p.id} ({fmt p.amount} to {who}): not employment (§3306(c)), so not wages"]
    else if !holds d "wage_candidate" [p.id] then
      L := L ++ [s!"payment {p.id} ({fmt p.amount} to {who}): excluded from wages by §3306(b)(2)-(15)"]
    else if !holds d "taxable_wage" [p.id] then
      L := L ++ [s!"payment {p.id} ({fmt p.amount} to {who}): wages of {fmt (portion * p.count)}, but {t} is not an employer for this service (§3306(a)), so not taxed"]
    else
      let w := portion * p.count
      total := total + w
      let capNote := if portion < p.amount then s!" (the $7,000 base of §3306(b)(1) cuts {fmt p.amount} per employee to {fmt portion})" else ""
      L := L ++ [s!"payment {p.id} ({fmt p.amount} to {who}): wages {fmt portion} per employee{capNote} × {p.count} = {fmt w}"]
  if holds d "employer" [t] then
    let tax := total * 6 / 100
    L := L ++ [s!"§3301: total wages paid by {t} in {cs.year} = {fmt total}; tax = 6% × {fmt total} = {fmt tax}"]
    pure (tax, L)
  else
    L := L ++ [s!"§3306(a): {t} is not an employer for {cs.year}, so no §3301 tax: {fmt 0}"]
    pure (0, L)

end Law

open Law in
def encode (j : Json) : Except String (List Fact) := do
  encodeCase (← parseCase j)

def rules : List Rule := Law.allRules

def templates : Templates := Law.allTemplates

open Law in
def amount (j : Json) (decided : List Fact) : Except String (Int × List String) := do
  let cs ← parseCase j
  let (it, l1) ← incomeTax cs decided
  let (ft, l2) ← futa cs decided
  let tot := it + ft
  let rounded := roundDollars tot
  let lines := [s!"Income tax of {cs.taxpayer} for {cs.year} (§1, §63, §151):"] ++ l1.map (· |> fun s => "  " ++ s) ++
    [s!"Employer excise tax of {cs.taxpayer} for {cs.year} (§3301, §3306):"] ++ l2.map (fun s => "  " ++ s) ++
    [s!"Total = {fmt it} + {fmt ft} = {fmt tot}, rounded to the nearest dollar = {rounded}"]
  pure (rounded, lines)

def model : SpecModel := { encode, rules, templates, decisions :=
  ["married", "spouse", "surviving_spouse", "head_of_household", "status_1a1", "status_1a2", "status_1b",
   "status_1c", "status_1d", "dependent", "qualifying_child", "qualifying_relative", "claimed_by_other",
   "treated_unmarried_7703b", "takes_standard_deduction", "itemizes_return", "std_deduction_zero",
   "aged_amount", "blind_amount", "exemption_self", "exemption_spouse", "exemption_dependent",
   "exemption_amount_zero", "employer", "employment", "wage_excluded", "taxable_wage"] }
