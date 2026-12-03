import Law.Facts

/-!
# The arithmetic

`amount` adds up the two taxes the statutes impose on a person:

* the income tax of §1, on taxable income (§63), after the standard deduction or
  the itemized deductions and the exemptions (§151);
* the excise tax of §3301 on an employer, 6 percent of the wages paid (§3306).

Every number is in model units (1/100000 dollar), so no percentage loses
anything before the final rounding of each tax to whole dollars. Each step
prints a trace line naming the subsection it applies.
-/

namespace Law

open Tribrach.Logic SpecKit

def holds (d : List Fact) (pred : String) (args : List String) : Bool :=
  d.any (fun f => f.pred == pred && f.args == args)

def argsOf (d : List Fact) (pred : String) : List (List String) :=
  (d.filter (·.pred == pred)).map (·.args)

/-- cents → model units -/
def cents (x : Int) : Int := x * 1000

/-- (taxable income over, tax at that point in cents, rate in thousandths) -/
def brackets : String → List (Int × Int × Int)
  | "joint" | "surviving_spouse" =>
    [(0, 0, 150), (3690000, 553500, 280), (8915000, 2016500, 310), (14000000, 3592850, 360),
     (25000000, 7552850, 396)]
  | "head_of_household" =>
    [(0, 0, 150), (2960000, 444000, 280), (7640000, 1754400, 310), (12750000, 3338500, 360),
     (25000000, 7748500, 396)]
  | "unmarried" =>
    [(0, 0, 150), (2210000, 331500, 280), (5350000, 1210700, 310), (11500000, 3117200, 360),
     (25000000, 7977200, 396)]
  | _ => -- married filing separately
    [(0, 0, 150), (1845000, 276750, 280), (4457500, 1008250, 310), (7000000, 1796425, 360),
     (12500000, 3776425, 396)]

def bracketRef : String → String
  | "joint" | "surviving_spouse" => "§1(a)"
  | "head_of_household" => "§1(b)"
  | "unmarried" => "§1(c)"
  | _ => "§1(d)"

def romans : List String := ["(i)", "(ii)", "(iii)", "(iv)", "(v)"]

def statusName : String → String
  | "joint" => "a married individual making a joint return"
  | "surviving_spouse" => "a surviving spouse"
  | "head_of_household" => "a head of household"
  | "unmarried" => "an unmarried individual"
  | _ => "a married individual filing a separate return"

/-- The applicable amount of §68(b). -/
def applicableAmount (fs : String) : Int × String :=
  match fs with
  | "joint" | "surviving_spouse" => (dollars 300000, "§68(b)(1)(A)")
  | "head_of_household" => (dollars 275000, "§68(b)(1)(B)")
  | "unmarried" => (dollars 250000, "§68(b)(1)(C)")
  | _ => (dollars 150000, "§68(b)(1)(D)")

def incomeTax (c : Case) (d : List Fact) : Except String (Int × List String) := do
  let T := c.taxpayer
  if !c.individual then
    return (0, ["§1 taxes individuals; the taxpayer is not an individual, so no income tax: 0"])
  let some fsFact := (d.filter (fun f => f.pred == "filing_status" && f.args.head? == some T)).head?
    | throw s!"no filing status could be decided for {T}"
  let fs := fsFact.args.getD 1 ""
  let mut tr : List String := []
  for (y, x) in unknownAgePairs c do
    tr := tr ++ [s!"note: the age of {y} is not given, so the age test of §152(c)(3) is treated as not met for {y} as {x}'s qualifying child (give born, age or child_age_ok to change this)"]
  tr := tr ++ [s!"income tax: {T} is {statusName fs}, so {bracketRef fs} applies"]
  -- gross and adjusted gross income
  let me := c.person T
  let spouse? := (argsOf d "married").filterMap (fun a => if a.head? == some T then a[1]? else none) |>.head?
  let mut gross := me.gross
  if fs == "joint" then
    match spouse? with
    | some s =>
      gross := gross + (c.person s).gross
      tr := tr ++ [s!"gross income: {showMoney me.gross} (T) + {showMoney (c.person s).gross} ({s}, joint return) = {showMoney gross}"]
    | none => tr := tr ++ [s!"gross income: {showMoney gross}"]
  else tr := tr ++ [s!"gross income: {showMoney gross}"]
  let agi := gross - c.ret.agiDeductions
  tr := tr ++ [s!"§62/§63(d)(1): adjusted gross income = {showMoney gross} - {showMoney c.ret.agiDeductions} deductions in arriving at it = {showMoney agi}"]
  -- exemptions (§151)
  let (applicable, appRef) := applicableAmount fs
  let unit := if fs == "married_separate" then dollars 1250 else dollars 2500
  let pct : Int :=
    if agi > applicable then min 100 (2 * ((agi - applicable + unit - 1) / unit)) else 0
  if agi > applicable then
    tr := tr ++ [s!"§151(d)(3): AGI {showMoney agi} exceeds the applicable amount {showMoney applicable} ({appRef}) by {showMoney (agi - applicable)}; 2 points per {showMoney unit} or fraction: reduction {pct}%"]
  let zeroYear := holds d "exemption_amount_zero_year" [T]
  let exemptionAmount := dollars 2000 * (100 - pct) / 100
  let exs := argsOf d "exemption_for" |>.filter (fun a => a.head? == some T)
  let mut exTotal : Int := 0
  for a in exs do
    let p := a.getD 1 ""
    let basis := a.getD 2 ""
    let zero := zeroYear || holds d "exemption_amount_zero" [T, p]
    let amt := if zero then 0 else exemptionAmount
    exTotal := exTotal + amt
    let why :=
      if zeroYear then "§151(d)(5): taxable years 2018 through 2025, the exemption amount is zero"
      else if zero then "§151(d)(2): the exemption amount is zero for a dependent of another taxpayer"
      else s!"§151(d)(1): exemption amount {showMoney (dollars 2000)}" ++
           (if pct > 0 then s!" reduced by {pct}% (§151(d)(3))" else "")
    let basisText := match basis with
      | "taxpayer" => "§151(b) the taxpayer"
      | "spouse" => "§151(b) the spouse"
      | "joint_spouse" => "§151(b) the spouse, who is also a taxpayer on the joint return"
      | _ => "§151(c) a dependent"
    tr := tr ++ [s!"exemption for {p} ({basisText}): {showMoney amt}  [{why}]"]
  tr := tr ++ [s!"exemptions total {showMoney exTotal} ({exs.length} exemption(s) allowed)"]
  -- deductions: the standard deduction (§63(b)-(c), (f)) and the itemized deductions (§63(d), §68)
  let mut stdLines : List String := []
  let mut stdValue : Int := 0
  if holds d "standard_deduction_zero" [T] then
    stdLines := ["§63(c)(6): the standard deduction is zero"]
  else
    let special := holds d "special_dollar_amounts" [T]
    let cAmt := dollars (if special then 12000 else 3000)
    let bAmt := dollars (if special then 18000 else 4400)
    let kinds := (argsOf d "basic_standard_deduction").filterMap (fun a =>
      if a.head? == some T then a[1]? else none)
    let kind := kinds.headD "other"
    let (basic, ref) := match kind with
      | "joint_or_surviving_spouse" => (2 * cAmt, s!"§63(c)(2)(A): 200% of {showMoney cAmt}")
      | "head_of_household" => (bAmt, "§63(c)(2)(B)")
      | _ => (cAmt, "§63(c)(2)(C)")
    let ref := if special then ref ++ ", with the amounts of §63(c)(7)" else ref
    stdLines := stdLines ++ [s!"basic standard deduction {showMoney basic}  [{ref}]"]
    let mut basic2 := basic
    if holds d "basic_deduction_limited" [T] then
      let earned := me.earned.getD me.gross
      let lim := max (dollars 500) (dollars 250 + earned)
      basic2 := min basic lim
      stdLines := stdLines ++ [s!"§63(c)(5): a dependent's basic standard deduction is at most the greater of $500 and $250 + earned income {showMoney earned} = {showMoney lim}: {showMoney basic2}"]
    let adds := (argsOf d "additional_amount").filter (fun a => a.head? == some T)
    let higher := holds d "higher_additional_amount" [T]
    let unitAdd := dollars (if higher then 750 else 600)
    let addTotal := unitAdd * (adds.length : Int)
    if adds.length > 0 then
      stdLines := stdLines ++ [s!"§63(f): {adds.length} additional amount(s) of {showMoney unitAdd}{if higher then " (§63(f)(3): unmarried, not a surviving spouse)" else ""} = {showMoney addTotal}  [{", ".intercalate (adds.map (fun a => a.getD 1 ""))}]"]
    stdValue := basic2 + addTotal
    stdLines := stdLines ++ [s!"§63(c)(1): standard deduction = {showMoney basic2} + {showMoney addTotal} = {showMoney stdValue}"]
  let mut itemLines : List String := []
  let mut item := c.ret.itemized
  if agi > applicable && !holds d "itemized_limitation_off" [T] then
    let excess := agi - applicable
    let a := ratePart excess 30
    let b := ratePart item 800
    let red := min a b
    itemLines := itemLines ++ [s!"§68(a): itemized deductions reduced by the lesser of 3% of the excess {showMoney excess} = {showMoney a} and 80% of {showMoney item} = {showMoney b}: {showMoney red}"]
    item := item - red
  else if holds d "itemized_limitation_off" [T] then
    itemLines := itemLines ++ ["§68(f): §68 does not apply to taxable years 2018 through 2025"]
  let mut itemizes := holds d "elects_to_itemize" [T]
  if !itemizes && c.ret.itemizeBest then
    -- the case leaves the election of §63(a)/(b) open: the taxpayer takes the larger deduction
    itemizes := item > stdValue
    tr := tr ++ [s!"§63(a), (b): the election to itemize is left open; itemized deductions {showMoney item} (after §68) against a standard deduction of {showMoney stdValue}: {if itemizes then "itemizing gives the lower tax" else "the standard deduction is at least as large"}"]
  let mut deduction : Int := 0
  if itemizes then
    tr := tr ++ itemLines
    tr := tr ++ [s!"§63(a): the taxpayer itemizes: itemized deductions {showMoney item}, no standard deduction"]
    deduction := item
  else
    tr := tr ++ stdLines
    deduction := stdValue
  let ti := max 0 (agi - deduction - exTotal)
  tr := tr ++ [s!"§63(a), (b): taxable income = max 0 ({showMoney agi} - {showMoney deduction} - {showMoney exTotal}) = {showMoney ti}"]
  -- the rate schedule
  let rows := brackets fs
  let idx := ((enumerate rows).filter (fun (_, r) => ti > cents r.1)).map (·.1) |>.getLast?.getD 0
  let (over, base, rate) := rows.getD idx (0, 0, 150)
  let over := cents over
  let base := cents base
  let tax := base + ratePart (ti - over) rate
  tr := tr ++ [s!"{bracketRef fs}{romans.getD idx ""}: {if idx == 0 then "" else showMoney base ++ ", plus "}{showRate rate} of {if idx == 0 then "taxable income" else "the excess"} {showMoney (ti - over)}{if idx == 0 then "" else " over " ++ showMoney over} = {showMoney tax}"]
  let rounded := roundDollars tax
  tr := tr ++ [s!"income tax rounded to whole dollars: {rounded}"]
  pure (rounded, tr)

def employerTax (c : Case) (d : List Fact) : Except String (Int × List String) := do
  let T := c.taxpayer
  let Y := c.year
  let isWage (id : String) := holds d "wage_remuneration" [id]
  let mut tr : List String := []
  if !holds d "employer" [T] then
    tr := tr ++ [s!"§3301: {T} is not an employer under §3306(a) for {Y}: no excise tax"]
    return (0, tr)
  let kinds := (argsOf d "wages_taxed").filterMap (fun a => if a.head? == some T then a[1]? else none)
  tr := tr ++ [s!"§3301: {T} is an employer for {Y} (§3306(a)); wages of these kinds are taxed: {", ".intercalate kinds}"]
  -- say why each payment of the year is or is not wages
  for e in c.employees do
    for p in e.payments do
      if p.year == Y then
        let id := p.id
        if isWage id then pure ()
        else
          let why :=
            if holds d "excepted_from_employment" [id] then "the service is excepted from employment (§3306(c))"
            else if holds d "excluded_from_wages" [id] then
              s!"excluded from wages ({", ".intercalate ((argsOf d "wage_exclusion").filterMap (fun a => if a.head? == some id then a[1]? else none))})"
            else "the service is not employment (§3306(c)(A), (B))"
          tr := tr ++ [s!"{id}: {showMoney p.amount} each x {p.count} paid in {Y} is not wages: {why}"]
  let ws := allocateWages c isWage Y
  let mut total : Int := 0
  for (p, w) in ws do
    let taxed := kinds.contains p.service
    let counted := if taxed then w * p.count else 0
    total := total + counted
    let limit := if w < p.amount then s!" (limited to {showMoney w} each by the $7,000 limit of §3306(b)(1))" else ""
    let note := if taxed then "" else s!" ({p.service} wages are not taxed on this employer, §3306(a)(4))"
    tr := tr ++ [s!"{p.id}: {showMoney p.amount} each paid in {Y}{limit}, {p.count} employee(s): wages {showMoney (w * p.count)}{note}"]
  tr := tr ++ [s!"§3301: total taxed wages for {Y} = {showMoney total}"]
  let tax := ratePart total 60
  tr := tr ++ [s!"§3301: tax = 6% of {showMoney total} = {showMoney tax}"]
  let rounded := roundDollars tax
  tr := tr ++ [s!"excise tax rounded to whole dollars: {rounded}"]
  pure (rounded, tr)

def totalTax (j : Lean.Json) (d : List Fact) : Except String (Int × List String) := do
  let c ← Case.parse j
  let (inc, t1) ← incomeTax c d
  let (emp, t2) ← employerTax c d
  pure (inc + emp, t1 ++ t2 ++ [s!"total tax for {c.year} = income tax {inc} + excise tax {emp}"])

end Law
