import Law.Basics

/-!
# Reading a case

`Case.parse` reads the case JSON (documented in INPUT.md) into plain structures.
Nothing here decides anything; the statutes are applied by the rules and by
`amount`.
-/

namespace Law

open Lean (Json JsonNumber)
open SpecKit

structure Person where
  name : String
  born : Option Int := none
  age : Option Int := none     -- age at the close of the taxable year, if no birth date is known
  died : Option Int := none
  blind : Bool := false
  nraAlways : Bool := false
  nraYears : List Int := []
  gross : Int := 0
  earned : Option Int := none
  joint : String := "no"        -- "no" | "yes" | "refund_only"
  /-- the age test of §152(c)(3) when no birth date or age is known (`child_age_ok`) -/
  childAgeOk : Option Bool := none
  /-- a qualifying child of a taxpayer who is not named in the case (§152(d)(1)(D)) -/
  qcOfOther : Bool := false
  deriving Inhabited

def Person.nraIn (p : Person) (y : Int) : Bool := p.nraAlways || p.nraYears.contains y

structure Marriage where
  a : String
  b : String
  on : Int
  divorced : Option Int := none
  separated : Option Int := none

structure Rel where
  person : String
  kind : String
  of_ : String

structure Household where
  members : List (String × Int × Int)   -- who, first day, last day (inside the taxable year)
  cost : List (String × Int)            -- who, percent of the cost furnished (× SCALE)

structure ReturnInfo where
  joint : Bool := false
  itemize : Bool := false
  itemizeBest : Bool := false   -- the election is left open: itemize only if that lowers the tax
  itemized : Int := 0
  agiDeductions : Int := 0
  spouseItemizes : Bool := false

structure Employer where
  kind : String := "private"
  american : Bool := true
  -- year, weeks with an employee, weeks with 5+ agricultural employees
  weeks : List (Int × Int × Int) := []

structure Status where
  name : String
  from_ : Option Int := none
  to_ : Option Int := none

structure Payment where
  id : String
  employee : String
  count : Int
  year : Int
  amount : Int
  date : Option Int
  sFrom : Int
  sTo : Int
  kind : String
  medium : String
  service : String
  place : String
  notInCourse : Bool
  underPlan : Bool
  termReason : String
  wouldHavePaid : Bool
  payee : String
  seq : Nat

structure Employee where
  name : String
  count : Int
  born : Option Int
  died : Option Int
  relationship : String
  citizen : Bool
  statuses : List Status
  payments : List Payment

structure Case where
  taxpayer : String
  year : Int
  individual : Bool
  people : List Person
  marriages : List Marriage
  rels : List Rel
  households : List Household
  ret : ReturnInfo
  employer : Employer
  employees : List Employee

def Case.person (c : Case) (n : String) : Person :=
  (c.people.find? (·.name == n)).getD { name := n }

def Case.names (c : Case) : List String := c.people.map (·.name)

/-! ## Vocabulary -/

/-- Kinds of relationship, as the statutes name them. -/
def canonRel (s : String) : Except String String :=
  match norm s with
  | "child" | "son" | "daughter" => pure "child"
  | "stepchild" | "stepson" | "stepdaughter" => pure "stepchild"
  | "descendant_of_child" | "grandchild" | "grandson" | "granddaughter" | "great_grandchild"
  | "descendant" | "grandchild_or_more_remote_descendant" => pure "descendant_of_child"
  | "sibling" | "brother" | "sister" => pure "sibling"
  | "stepsibling" | "stepbrother" | "stepsister" => pure "stepsibling"
  | "niece_nephew" | "niece" | "nephew" | "child_of_sibling" => pure "niece_nephew"
  | "descendant_of_sibling" | "descendant_of_stepsibling" => pure "descendant_of_sibling"
  | "parent" | "father" | "mother" => pure "parent"
  | "ancestor" | "grandparent" | "grandfather" | "grandmother" | "great_grandparent" => pure "ancestor"
  | "stepparent" | "stepfather" | "stepmother" => pure "stepparent"
  | "aunt_uncle" | "aunt" | "uncle" | "sibling_of_parent" => pure "aunt_uncle"
  | "in_law" | "son_in_law" | "daughter_in_law" | "father_in_law" | "mother_in_law"
  | "brother_in_law" | "sister_in_law" => pure "in_law"
  | other => throw s!"unknown relationship \"{other}\" (see INPUT.md for the list)"

/-- If "Y is X's `k`", then "X is Y's `inverse k`". -/
def invRel : String → Option String
  | "child" => some "parent"
  | "parent" => some "child"
  | "stepchild" => some "stepparent"
  | "stepparent" => some "stepchild"
  | "descendant_of_child" => some "ancestor"
  | "ancestor" => some "descendant_of_child"
  | "sibling" => some "sibling"
  | "stepsibling" => some "stepsibling"
  | "niece_nephew" => some "aunt_uncle"
  | "aunt_uncle" => some "niece_nephew"
  | _ => none

def canonService (s : String) : Except String String :=
  match norm s with
  | "general" | "other" | "ordinary" | "business" | "" => pure "general"
  | "agricultural" | "agricultural_labor" | "agriculture" | "farm" | "farm_labor" => pure "agricultural"
  | "domestic" | "domestic_service" | "household" => pure "domestic"
  | o => throw s!"unknown service kind \"{o}\" (general, agricultural or domestic)"

def canonPlace (s : String) : Except String String :=
  match norm s with
  | "us" | "united_states" | "usa" | "in_us" | "inside_us" => pure "us"
  | "outside_us" | "abroad" | "outside" | "foreign" | "outside_united_states" => pure "outside"
  | "contiguous_country" | "contiguous" | "contiguous_country_with_agreement"
  | "canada_or_mexico" => pure "contiguous"
  | o => throw s!"unknown place \"{o}\" (us, outside_us or contiguous_country)"

def canonMedium (s : String) : Except String String :=
  match norm s with
  | "cash" => pure "cash"
  | "noncash" | "non_cash" | "other" | "in_kind" | "benefit" | "benefits" | "goods" => pure "other"
  | o => throw s!"unknown medium \"{o}\" (cash or other)"

def canonPayKind (s : String) : Except String String :=
  match norm s with
  | "remuneration" | "wages" | "pay" | "salary" | "" => pure "remuneration"
  | "sickness_accident_plan" | "sickness_or_accident" | "sickness_or_accident_plan"
  | "sickness" | "accident" | "disability_plan" | "sickness_accident" => pure "sickness_accident_plan"
  | "death_plan" | "death_benefit" | "death" => pure "death_plan"
  | "termination_plan" | "termination" | "termination_payment" | "severance" => pure "termination_plan"
  | o => throw s!"unknown payment kind \"{o}\" (see INPUT.md)"

def canonStatus (s : String) : Except String String :=
  match norm s with
  | "committed_to_penal_institution" | "committed" | "jail" | "prison" | "prisoner"
  | "committed_to_jail" | "penal" | "inmate" => pure "committed_to_penal_institution"
  | "student" | "student_of_employer" | "enrolled_student" | "student_regularly_attending" =>
    pure "student_of_employer"
  | "spouse_of_student" | "spouse_of_student_of_employer" => pure "spouse_of_student_of_employer"
  | "patient" | "hospital_patient" | "patient_of_employer" => pure "patient_of_employer"
  | "student_nurse" => pure "student_nurse"
  | "h2a_alien" | "h_2a" | "alien_admitted_for_agricultural_labor" | "h2a" => pure "h2a_alien"
  | o => throw s!"unknown employee status \"{o}\" (see INPUT.md)"

def canonEmployerKind (s : String) : Except String String :=
  match norm s with
  | "private" | "other" | "business" | "" => pure "private"
  | "us_government" | "united_states_government" | "federal_government" | "federal" =>
    pure "us_government"
  | "state" | "state_or_political_subdivision" | "political_subdivision" | "local_government"
  | "state_or_local_government" => pure "state"
  | "foreign_government" => pure "foreign_government"
  | "international_organization" => pure "international_organization"
  | "school" | "college" | "university" | "school_college_or_university" => pure "school"
  | "hospital" => pure "hospital"
  | "nurses_training_school" => pure "nurses_training_school"
  | o => throw s!"unknown employer kind \"{o}\" (see INPUT.md)"

/-! ## Parsing -/

def parsePerson (j : Json) : Except String Person := do
  let name ← getStr j "name"
  let nra : Bool × List Int ←
    match j.getObjVal? "nonresident_alien" with
    | .ok (.bool b) => pure (b, [])
    | .ok (.arr a) => pure (false, a.toList.filterMap (fun x => (x.getInt?).toOption))
    | _ => pure (false, [])
  let joint ←
    match j.getObjVal? "joint_return" with
    | .ok (.bool b) => pure (if b then "yes" else "no")
    | .ok (.str s) =>
      match norm s with
      | "yes" | "true" | "joint" => pure "yes"
      | "no" | "false" | "none" | "" => pure "no"
      | "refund_only" | "only_for_refund" | "refund" => pure "refund_only"
      | o => throw s!"person {name}: joint_return \"{o}\" must be true, false or \"refund_only\""
    | _ => pure "no"
  let age := optInt j "age"
  let born ← optDate j "born"
  pure { name
         born := born
         age
         died := ← optDate j "died"
         blind := ← boolOr j "blind" false
         nraAlways := nra.1
         nraYears := nra.2
         gross := ← moneyOr j "gross_income" 0
         earned := ← optMoney j "earned_income"
         childAgeOk := (match j.getObjVal? "child_age_ok" with | .ok (.bool b) => some b | _ => none)
         qcOfOther := ← boolOr j "qualifying_child_of_other_taxpayer" false
         joint }

def parseMarriage (j : Json) : Except String Marriage := do
  let sp := strs j "spouses"
  match sp with
  | [a, b] =>
    pure { a, b
           on := (← optDate j "on").getD (jan1 1) -- an undated marriage is taken as long past
           divorced := ← optDate j "divorced"
           separated := ← optDate j "separated" }
  | _ => throw "each marriage needs \"spouses\": [name, name]"

def parseRel (j : Json) : Except String Rel := do
  pure { person := ← getStr j "person", kind := ← canonRel (← getStr j "is"), of_ := ← getStr j "of" }

def parseMember (year : Int) (j : Json) : Except String (String × Int × Int) := do
  match j with
  | .str s => pure (s, jan1 year, dec31 year)
  | _ =>
    let n ← getStr j "name"
    let f := max (jan1 year) ((← optDate j "from").getD (jan1 year))
    let t := min (dec31 year) ((← optDate j "to").getD (dec31 year))
    pure (n, f, t)

def parseHousehold (year : Int) (j : Json) : Except String Household := do
  let f := (← optDate j "from").getD (jan1 year)
  let t := (← optDate j "to").getD (dec31 year)
  let ms ← (← arrOr j "members").toList.mapM (parseMember year)
  let ms := ms.map (fun (n, a, b) => (n, max a (max f (jan1 year)), min b (min t (dec31 year))))
  let cost : List (String × Int) ←
    match j.getObjVal? "cost_percent" with
    | .ok (.obj o) =>
      o.toList.mapM (fun (k, v) =>
        match v with
        | .num n => pure (k, moneyOfNum n)
        | _ => throw s!"cost_percent for {k} must be a number")
    | _ => pure []
  let cost := match optStr j "maintained_by" with
    | some n => cost ++ [(n, 100 * SCALE)]
    | none => cost
  pure { members := ms, cost }

/-- The return's settings may be in "return" or, as a convenience, at the top level of the case. -/
def parseReturn (r top : Json) : Except String ReturnInfo := do
  let src (k : String) : Json := if has r k && !isNull r k then r else top
  let joint ← if has r "joint" && !isNull r "joint" then boolOr r "joint" false
              else boolOr top "joint_return" false
  let (itemize, itemizeBest) : Bool × Bool ←
    match (src "itemize").getObjVal? "itemize" with
    | .ok (.bool b) => pure (b, false)
    | .ok (.str s) =>
      match norm s with
      | "if_better" | "best" | "better" | "lower_tax" | "whichever_is_better" => pure (false, true)
      | "yes" | "true" => pure (true, false)
      | "no" | "false" | "" => pure (false, false)
      | o => throw s!"\"itemize\" must be true, false or \"if_better\" (not \"{o}\")"
    | .ok .null | .error _ => pure (false, false)
    | .ok _ => throw "\"itemize\" must be true, false or \"if_better\""
  pure { joint
         itemize, itemizeBest
         itemized := ← moneyOr (src "itemized_deductions") "itemized_deductions" 0
         agiDeductions := ← moneyOr (src "deductions_for_agi") "deductions_for_agi" 0
         spouseItemizes := ← boolOr (src "spouse_itemizes") "spouse_itemizes" false }

def parseEmployer (j : Json) : Except String Employer := do
  let ws ← (← arrOr j "weeks").toList.mapM (fun w => do
    pure ((← getInt w "year"), ((optInt w "weeks_with_an_employee").getD 0),
          ((optInt w "weeks_with_5_agricultural_employees").getD 0)))
  pure { kind := ← canonEmployerKind (strOr j "kind" "private")
         american := ← boolOr j "american" true
         weeks := ws }

def parseStatus (j : Json) : Except String Status := do
  match j with
  | .str s => pure { name := ← canonStatus s }
  | _ => pure { name := ← canonStatus (← getStr j "status")
                from_ := ← optDate j "from"
                to_ := ← optDate j "to" }

def parsePayment (ename : String) (count : Int) (dflt : Json) (k : Nat) (j : Json) :
    Except String Payment := do
  let year ← getInt j "year"
  let amount ← moneyOr j "amount" 0
  let date ← optDate j "date"
  let one ← optDate j "service_date"
  let sf ← optDate j "service_from"
  let st ← optDate j "service_to"
  let (sFrom, sTo) :=
    match one, sf, st, date with
    | some d, _, _, _ => (d, d)
    | none, some a, some b, _ => (a, b)
    | none, some a, none, _ => (a, dec31 year)
    | none, none, some b, _ => (jan1 year, b)
    | none, none, none, some d => (d, d)
    | none, none, none, none => (jan1 year, dec31 year)
  let pick (key : String) : Option String := (optStr j key).orElse (fun _ => optStr dflt key)
  let kind ← canonPayKind ((optStr j "kind").getD "remuneration")
  pure { id := s!"{ename}#{k}", employee := ename, count, year, amount, date, sFrom, sTo, kind
         medium := ← canonMedium ((pick "medium").getD "cash")
         service := ← canonService ((pick "service").getD "general")
         place := ← canonPlace ((pick "place").getD "us")
         notInCourse := ← boolOr j "not_in_course_of_employers_business" false
         underPlan := ← boolOr j "under_employer_plan" true
         termReason := norm ((optStr j "termination_reason").getD "")
         wouldHavePaid := ← boolOr j "would_have_been_paid_anyway" false
         payee := norm ((optStr j "payee").getD "employee")
         seq := k }

def parseEmployee (i : Nat) (names : List String) (j : Json) : Except String Employee := do
  let name := (optStr j "name").getD s!"employees{i + 1}"
  let name := if (names.filter (· == name)).length > 1 then s!"{name}#{i + 1}" else name
  let count := (optInt j "count").getD 1
  if count < 1 then throw s!"employee {name}: count must be at least 1"
  let statuses ← (arrOr j "statuses").bind (fun a => a.toList.mapM parseStatus)
  let pays ← (enumerate (← arrOr j "payments").toList).mapM (fun (k, p) => parsePayment name count j (k + 1) p)
  pure { name, count
         born := ← optDate j "born"
         died := ← optDate j "died"
         relationship := norm ((optStr j "relationship_to_employer").getD "")
         citizen := ← boolOr j "us_citizen" true
         statuses
         payments := pays }

def Case.parse (j : Json) : Except String Case := do
  let taxpayer ← match optStr j "taxpayer" with
    | some t => pure t
    | none => throw "the case needs \"taxpayer\": the name of the person whose tax is asked for"
  let year ← match optInt j "year" with
    | some y => pure y
    | none => throw "the case needs \"year\": the taxable year, as a number such as 2019"
  let people ← (← arrOr j "people").toList.mapM parsePerson
  -- an age at the close of the taxable year stands in for a missing birth date (taken as Jan 1)
  let people := people.map (fun p =>
    match p.born, p.age with
    | none, some a => { p with born := some (jan1 (year - a)) }
    | _, _ => p)
  let marriages ← (← arrOr j "marriages").toList.mapM parseMarriage
  let rels ← (← arrOr j "relations").toList.mapM parseRel
  let households ← (← arrOr j "households").toList.mapM (parseHousehold year)
  let retJ := match j.getObjVal? "return" with
    | .ok r@(.obj _) => r
    | _ => Json.mkObj []
  let ret ← parseReturn retJ j
  let employer ← match j.getObjVal? "employer" with
    | .ok .null | .error _ => pure ({} : Employer)
    | .ok r => parseEmployer r
  let emps := (← arrOr j "employees").toList
  let enames := emps.map (fun e => (optStr e "name").getD "")
  let employees ← (enumerate emps).mapM (fun (i, e) => parseEmployee i enames e)
  -- everybody who is mentioned is a person, even without a record in "people"
  let mentioned := [taxpayer] ++ marriages.flatMap (fun m => [m.a, m.b]) ++
    rels.flatMap (fun r => [r.person, r.of_]) ++
    households.flatMap (fun h => h.members.map (·.1) ++ h.cost.map (·.1))
  let known := people.map (·.name)
  let extra := (uniq mentioned).filter (fun n => !known.contains n)
  let people := people ++ extra.map (fun n => { name := n })
  -- convenience: the taxpayer's income may be given at the top level of the case
  let mine := (← arrOr j "people").toList.find? (fun p => optStr p "name" == some taxpayer)
  let people ← people.mapM (fun p => do
    if p.name == taxpayer then
      let hasOwnGross := mine.any (fun m => has m "gross_income")
      let hasOwnEarned := mine.any (fun m => has m "earned_income")
      let g ← moneyOr j "gross_income" p.gross
      let e ← optMoney j "earned_income"
      pure { p with gross := if hasOwnGross then p.gross else g
                    earned := if hasOwnEarned then p.earned else e }
    else pure p)
  pure { taxpayer, year, individual := ← boolOr j "individual" true, people, marriages, rels,
         households, ret, employer, employees }

end Law
