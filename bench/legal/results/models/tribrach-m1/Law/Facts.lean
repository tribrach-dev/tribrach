import Law.Input
import Law.Rules

/-!
# From a case to given facts

`baseFacts` turns the case into plain facts. It does the calendar and counting
work that Datalog rules cannot do (is a date before another, how many days did
two people share a home, is a sum at least $1,500) and nothing else: every
*legal* conclusion is left to the rules in `Law.Rules`.
-/

namespace Law

open Tribrach.Logic SpecKit

def ageOn (born on : Int) : Int :=
  let (by_, bm, bd) := civilFromDays born
  let (ay, am, ad) := civilFromDays on
  ay - by_ - (if am < bm || (am == bm && ad < bd) then 1 else 0)

/-! ## Homes -/

def Household.interval? (h : Household) (n : String) : Option (Int × Int) :=
  (h.members.find? (fun m => m.1 == n)).bind (fun m => if m.2.1 ≤ m.2.2 then some m.2 else none)

def Household.furnishesOverHalf (h : Household) (n : String) : Bool :=
  h.cost.any (fun p => p.1 == n && p.2 > 50 * SCALE)

def coveredDays (y : Int) (ivs : List (Int × Int)) : Int :=
  let ks := ((List.range (daysInYear y).toNat).map (fun (k : Nat) => (k : Int))).filter (fun k =>
    ivs.any (fun iv => iv.1 ≤ jan1 y + k && jan1 y + k ≤ iv.2))
  (ks.length : Int)

/-- Days on which both `x` and `y` are members of a household that satisfies `keep`. -/
def sharedIntervals (c : Case) (keep : Household → Bool) (x y : String) : List (Int × Int) :=
  c.households.filterMap (fun h =>
    if keep h then
      match h.interval? x, h.interval? y with
      | some (a1, b1), some (a2, b2) =>
        let a := max a1 a2
        let b := min b1 b2
        if a ≤ b then some (a, b) else none
      | _, _ => none
    else none)

/-! ## Marriages -/

/-- The date on which `p`'s marital status is determined: the end of the taxable year,
or the day a spouse died during it (§7703(a)(1)). -/
def determinationDate (c : Case) (p : String) : Int :=
  let ds := c.marriages.filterMap (fun m =>
    let other? := if m.a == p then some m.b else if m.b == p then some m.a else none
    match other? with
    | none => none
    | some s =>
      match (c.person s).died with
      | some dd =>
        if jan1 c.year ≤ dd && dd ≤ dec31 c.year && m.on ≤ dd && m.divorced.all (· > dd)
        then some dd else none
      | none => none)
  ds.foldl min (dec31 c.year)

/-- Marriages `(self, spouse, marriage)` in which `p` is one of the two. -/
def marriagesOf (c : Case) (p : String) : List (String × Marriage) :=
  c.marriages.filterMap (fun m =>
    if m.a == p then some (m.b, m) else if m.b == p then some (m.a, m) else none)

/-! ## Facts about people, marriages, homes -/

def qcKinds : List String :=
  ["child", "descendant_of_child", "sibling", "stepsibling", "niece_nephew", "descendant_of_sibling"]

def allRels (c : Case) : List (String × String × String) :=
  let direct := c.rels.map (fun r => (r.person, r.kind, r.of_))
  let inv := c.rels.filterMap (fun r => (invRel r.kind).map (fun k => (r.of_, k, r.person)))
  let all := direct ++ inv
  all.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Pairs `(y, x)` where `y` could be `x`'s qualifying child but `y`'s age is not given in any form:
the age test of §152(c)(3) cannot be shown, so it is treated as not met (and the trace says so). -/
def unknownAgePairs (c : Case) : List (String × String) :=
  let pairs := (allRels c).filter (fun r => qcKinds.contains r.2.1) |>.map (fun r => (r.1, r.2.2))
  let pairs := pairs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []
  pairs.filter (fun (y, _) => (c.person y).born.isNone && (c.person y).childAgeOk.isNone)

def peopleFacts (c : Case) : Except String (List Fact) := do
  let Y := c.year
  let T := c.taxpayer
  let mut fs : List Fact := []
  for p in c.people do
    let n := p.name
    fs := fs ++ [fact "person" [n]]
    if p.nraIn Y then fs := fs ++ [fact "nonresident_alien" [n]]
    if p.blind then fs := fs ++ [fact "blind" [n]]
    if let some b := p.born then
      if Y - yearOf b ≥ 65 then fs := fs ++ [fact "aged" [n]]
    if p.gross == 0 then fs := fs ++ [fact "has_no_income" [n]]
    if p.qcOfOther then fs := fs ++ [fact "qualifying_child_of_other" [n]]
    if p.joint != "no" then fs := fs ++ [fact "joint_return_filed" [n]]
    if p.joint == "yes" then fs := fs ++ [fact "joint_return_not_only_for_refund" [n]]
  -- relationships, with the inverse that follows from each
  let rels := allRels c
  for (y, k, x) in rels do
    fs := fs ++ [fact "rel" [y, k, x]]
  -- age requirements of §152(c)(3) wherever a qualifying-child relationship is possible
  let pairs := (rels.filter (fun r => qcKinds.contains r.2.1)).map (fun r => (r.1, r.2.2))
  let pairs := pairs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []
  for (y, x) in pairs do
    match (c.person y).childAgeOk, (c.person y).born with
    | some ok, _ => if ok then fs := fs ++ [fact "meets_age_requirements" [y, x]]
    | none, none => pure ()   -- age unknown: the test is not met (see `unknownAgePairs`)
    | none, some by_ =>
      let younger := match (c.person x).born with
        | some bx => bx < by_
        | none => true
      if younger && Y - yearOf by_ < 25 then fs := fs ++ [fact "meets_age_requirements" [y, x]]
  let _ := T
  pure fs

def marriageFacts (c : Case) : Except String (List Fact) := do
  let Y := c.year
  let T := c.taxpayer
  let mut fs : List Fact := []
  for m in c.marriages do
    for (p, s) in [(m.a, m.b), (m.b, m.a)] do
      let d := determinationDate c p
      let sp := c.person s
      if (c.person p).died.all (· ≥ d) then fs := fs ++ [fact "living_at_determination" [p]]
      if m.on ≤ d then fs := fs ++ [fact "marriage_began" [p, s]]
      if sp.died.all (· ≥ d) then fs := fs ++ [fact "spouse_alive_at_determination" [p, s]]
      if m.divorced.any (· ≤ d) then fs := fs ++ [fact "divorce_decree" [p, s]]
      if m.separated.any (· ≤ d) then fs := fs ++ [fact "separation_decree" [p, s]]
      -- "was the spouse at any time during the year, determined without regard to §7703"
      if m.on ≤ dec31 Y && m.divorced.all (· ≥ jan1 Y) && sp.died.all (· ≥ jan1 Y) &&
         (c.person p).died.all (· ≥ jan1 Y) then
        fs := fs ++ [fact "was_spouse_during_year" [p, s]]
      -- §7703(b)(3): spouse not a member of the home kept up by `p` during the last 6 months
      let last6 := daysFromCivil Y 7 1
      let inHome := c.households.any (fun h =>
        h.furnishesOverHalf p &&
        match h.interval? s with
        | some (a, b) => a ≤ dec31 Y && b ≥ last6
        | none => false)
      if !inHome then fs := fs ++ [fact "spouse_not_a_member_last_six_months" [p, s]]
  -- surviving spouse facts (only the taxpayer)
  let mine := marriagesOf c T
  let died : List (String × Int × Marriage) := mine.filterMap (fun (s, m) =>
    match (c.person s).died with
    | some dd =>
      if jan1 (Y - 2) ≤ dd && dd ≤ dec31 (Y - 1) && m.on ≤ dd && m.divorced.all (· > dd) &&
         m.separated.all (· > dd) then some (s, dd, m) else none
    | none => none)
  for (s, dd, _) in died do
    fs := fs ++ [fact "spouse_died_in_preceding_two_years" [T, s]]
    let yd := yearOf dd
    if !(c.person T).nraIn yd && !(c.person s).nraIn yd then
      fs := fs ++ [fact "joint_return_could_have_been_made" [T, s]]
  let remarried := died.any (fun (_, dd, m0) =>
    mine.any (fun (_, m) => m.on > dd && m.on ≤ dec31 Y && !(m.a == m0.a && m.b == m0.b && m.on == m0.on)))
  if remarried then fs := fs ++ [fact "remarried_before_close" [T]]
  pure fs

def homeFacts (c : Case) : Except String (List Fact) := do
  let Y := c.year
  let D := daysInYear Y
  let names := c.names
  let mut fs : List Fact := []
  for x in names do
    for y in names do
      if x != y then
        let anyH : Household → Bool := fun _ => true
        let maint : Household → Bool := fun h => h.furnishesOverHalf x
        let sa := coveredDays Y (sharedIntervals c anyH x y)
        if 2 * sa > D then fs := fs ++ [fact "same_abode_over_half_year" [x, y]]
        if sa == D then fs := fs ++ [fact "same_abode_all_year" [x, y]]
        let mh := coveredDays Y (sharedIntervals c maint x y)
        if 2 * mh > D then fs := fs ++ [fact "maintains_home_over_half_year_for" [x, y]]
        if mh == D then fs := fs ++ [fact "maintains_home_all_year_for" [x, y]]
        let yiv := c.households.filterMap (fun h => if h.furnishesOverHalf x then h.interval? y else none)
        if coveredDays Y yiv == D then fs := fs ++ [fact "maintains_household_all_year_for" [x, y]]
  pure fs

def returnFacts (c : Case) : List Fact :=
  let T := c.taxpayer
  [fact "taxpayer" [T], fact "calendar_year" [toString c.year]] ++
  when c.individual (fact "individual" [T]) ++
  when (2018 ≤ c.year && c.year ≤ 2025) (fact "taxable_year_2018_through_2025" [T]) ++
  when c.ret.joint (fact "elects_joint_return" [T]) ++
  when (!c.ret.joint) (fact "files_separate_return" [T]) ++
  when c.ret.itemize (fact "elects_to_itemize" [T]) ++
  when c.ret.spouseItemizes (fact "spouse_itemizes" [T])

/-! ## Payments to employees -/

def Payment.isIn (p : Payment) (y : Int) : Bool := p.year == y

def allPayments (c : Case) : List Payment := c.employees.flatMap (·.payments)

def statusApplies (s : Status) (p : Payment) : Bool :=
  s.from_.all (· ≤ p.sFrom) && s.to_.all (· ≥ p.sTo)

def paymentFacts (c : Case) : Except String (List Fact) := do
  let mut fs : List Fact := []
  fs := fs ++ [fact "employer_kind" [c.employer.kind]]
  if c.employer.american then fs := fs ++ [fact "employer_is_american"]
  for e in c.employees do
    for p in e.payments do
      let id := p.id
      fs := fs ++ [fact "payment" [id], fact "service_kind" [id, p.service],
        fact "paid_in_year" [id, toString p.year],
        fact "service_in_year" [id, toString (yearOf p.sTo)],
        fact "payment_of_kind" [id, p.kind]]
      fs := fs ++ [if p.medium == "cash" then fact "paid_in_cash" [id] else fact "paid_in_other_medium" [id]]
      if p.place == "us" then fs := fs ++ [fact "performed_in_united_states" [id]]
      else fs := fs ++ [fact "performed_outside_united_states" [id]]
      if p.place == "contiguous" then
        fs := fs ++ [fact "performed_in_contiguous_country_with_agreement" [id]]
      if e.citizen then fs := fs ++ [fact "employee_is_us_citizen" [id]]
      for s in e.statuses do
        if statusApplies s p then fs := fs ++ [fact "status_during_service" [id, s.name]]
      match e.relationship with
      | "parent" => fs := fs ++ [fact "employee_is_parent_of_employer" [id]]
      | "spouse" => fs := fs ++ [fact "employee_is_spouse_of_employer" [id]]
      | "child" =>
        match e.born with
        | some b => if ageOn b p.sTo < 21 then fs := fs ++ [fact "employee_is_child_under_21_of_employer" [id]]
        | none => throw s!"employee {e.name}: \"born\" is needed to apply §3306(c)(5)(B) (child under 21)"
      | "" => pure ()
      | o => throw s!"employee {e.name}: relationship_to_employer must be child, parent or spouse (not \"{o}\")"
      if p.notInCourse then fs := fs ++ [fact "remuneration_not_in_course_of_business" [id]]
      if p.underPlan then fs := fs ++ [fact "paid_under_employer_plan" [id]]
      if p.termReason == "death" || p.termReason == "disability" || p.termReason == "retirement_for_disability"
         || p.termReason == "disability_retirement" || p.termReason == "death_or_disability" then
        fs := fs ++ [fact "terminated_by_death_or_disability_retirement" [id]]
      if p.wouldHavePaid then fs := fs ++ [fact "would_have_been_paid_anyway" [id]]
      if p.payee == "survivor_or_estate" || p.payee == "survivor" || p.payee == "estate" then
        match e.died with
        | some dd => if p.year > yearOf dd then
            fs := fs ++ [fact "paid_to_survivor_or_estate_after_year_of_death" [id]]
        | none => throw s!"employee {e.name}: \"died\" is needed for a payment to a survivor or estate (§3306(b)(15))"
  -- yearly totals the thresholds of §3306(c)(1), (2) refer to (cash remuneration, before any limit)
  let ps := allPayments c
  let years := uniq ((([c.year - 2, c.year - 1, c.year] ++ ps.flatMap (fun p => [p.year, yearOf p.sTo])
    ++ c.employer.weeks.map (·.1)).flatMap (fun y => [y, y - 1])).map toString)
  for ys in years do
    let y := ys.toInt!
    fs := fs ++ [fact "preceding_calendar_year" [ys, toString (y - 1)]]
    let cash (kind : String) : Int := (ps.filter (fun p =>
      p.service == kind && p.kind == "remuneration" && p.medium == "cash" && p.year == y)).foldl
        (fun a p => a + p.amount * p.count) 0
    if cash "agricultural" ≥ dollars 20000 then fs := fs ++ [fact "ag_cash_20000" [ys]]
    if cash "domestic" ≥ dollars 1000 then fs := fs ++ [fact "domestic_cash_1000" [ys]]
  for (y, w, wa) in c.employer.weeks do
    if w ≥ 10 then fs := fs ++ [fact "ten_weeks_with_an_employee" [toString y]]
    if wa ≥ 10 then fs := fs ++ [fact "ten_weeks_with_5_agricultural_employees" [toString y]]
  pure fs

def baseFacts (c : Case) : Except String (List Fact) := do
  pure (returnFacts c ++ (← peopleFacts c) ++ (← marriageFacts c) ++ (← homeFacts c) ++ (← paymentFacts c))

/-! ## Wages and the $7,000 limit (§3306(b)(1)) -/

def WAGE_BASE : Int := dollars 7000

/-- For each payment in year `y` that is wages, the part (per employee) that counts after the
$7,000 limit: the first $7,000 of the remuneration paid to an individual in the year. -/
def allocateWages (c : Case) (isWage : String → Bool) (y : Int) : List (Payment × Int) :=
  c.employees.flatMap (fun e =>
    let ps := e.payments.filter (fun p => p.year == y && isWage p.id)
    let key (p : Payment) : Int := p.date.getD (jan1 y)
    let ps := (ps.toArray.qsort (fun a b => key a < key b || (key a == key b && a.seq < b.seq))).toList
    let step := fun (acc : Int × List (Payment × Int)) (p : Payment) =>
      let counted := min p.amount (max 0 (WAGE_BASE - acc.1))
      (acc.1 + counted, acc.2 ++ [(p, counted)])
    (ps.foldl step (0, [])).2)

def sumWages (ws : List (Payment × Int)) (keep : Payment → Bool) : Int :=
  ws.foldl (fun a (p, w) => if keep p then a + w * p.count else a) 0

def wageThresholdFacts (c : Case) (res : Result) : List Fact :=
  let isWage (id : String) : Bool := res.db.any (fun d => d.1.pred == "wage_remuneration" && d.1.args == [id])
  let ys := uniq ((allPayments c).map (fun p => toString p.year))
  ys.flatMap (fun ys =>
    let y := ys.toInt!
    let ws := allocateWages c isWage y
    when (sumWages ws (fun p => p.service != "domestic") ≥ dollars 1500) (fact "wages_1500" [ys]) ++
    when (sumWages ws (fun p => p.service == "agricultural") ≥ dollars 20000) (fact "ag_wages_20000" [ys]) ++
    when (sumWages ws (fun p => p.service == "domestic" && p.medium == "cash") ≥ dollars 1000)
      (fact "domestic_cash_wages_1000" [ys]))

/-! ## Who is barred from claiming dependents (§152(b)(1)) -/

/-- An individual who is a dependent of a taxpayer is treated as having no dependents
(§152(b)(1)). Whether a claimant is himself a dependent can depend on another claim, so this
follows the claims up the chain. If two claims chase each other in a circle (each person could be
the other's dependent), the statutes do not say which stands; the claim of a qualifying child
beats that of a qualifying relative, and a claim by an older person beats one by a younger person.
If that still leaves a circle, nobody in it may claim. -/
def barredClaimants (c : Case) (res : Result) : List Fact :=
  let has (pred : String) (y x : String) : Bool :=
    res.db.any (fun d => d.1.pred == pred && d.1.args == [y, x])
  let cands : List (String × String × Nat) := res.db.filterMap (fun d =>
    if d.1.pred == "dependent_candidate" then
      match d.1.args with
      | [y, x] =>
        let cls : Nat := if has "qualifying_child" y x then 0
          else if has "qualifying_relative_by_relationship" y x then 1 else 2
        let younger : Nat :=
          match (c.person x).born, (c.person y).born with
          | some bx, some by_ => if bx ≥ by_ then 1 else 0
          | _, _ => 0
        some (y, x, cls * 2 + younger)
      | _ => none
    else none)
  let firsts (d : List (String × String × Nat)) : List String := d.map (·.1)
  let step (cs d : List (String × String × Nat)) := cs.filter (fun p => !(firsts d).contains p.2.1)
  let rec iter (cs : List (String × String × Nat)) : Nat → List (String × String × Nat) → List (String × String × Nat)
    | 0, d => d
    | k + 1, d => iter cs k (step cs d)
  let rec resolve (fuel : Nat) (cs : List (String × String × Nat)) : List String :=
    let dn := iter cs (2 * cs.length + 4) cs
    let dn1 := step cs dn
    let undecided := cs.filter (fun p => dn.contains p != dn1.contains p)
    match fuel with
    | 0 => uniq (firsts dn ++ firsts dn1)
    | fuel + 1 =>
      if undecided.isEmpty then firsts dn
      else
        let worst := undecided.foldl (fun m p => max m p.2.2) 0
        let best := undecided.foldl (fun m p => min m p.2.2) worst
        if worst == best then uniq (firsts dn ++ firsts dn1)
        else resolve fuel (cs.filter (fun p => !(undecided.contains p && p.2.2 == worst)))
  (uniq (resolve (cands.length + 1) cands)).map (fun x => fact "claimant_barred" [x])

/-! ## Staging -/

def freezeOf (res : Result) (pairs : List (String × String)) : List Fact :=
  res.db.filterMap (fun d =>
    match pairs.find? (fun p => p.1 == d.1.pred) with
    | some p => some { d.1 with pred := p.2 }
    | none => none)

def encodeCase (c : Case) : Except String (List Fact) := do
  let mut facts ← baseFacts c
  let mut acc : List Rule := []
  for st in stages do
    acc := acc ++ st.rules
    let res := saturate facts acc
    if !res.complete then throw "internal error: the rules did not finish"
    facts := facts ++ freezeOf res st.freeze
    if st.tag == "barred" then facts := facts ++ barredClaimants c res
    if st.tag == "wages" then facts := facts ++ wageThresholdFacts c res
  pure facts

end Law
