# Writing a case

A case is one JSON file. Run it with

```
./why case.json            # statuses with why trees, then the amount with a trace
./why case.json facts      # the facts the case turned into
./why case.json whynot head_of_household Alice
```

The last line of the output is the total tax the **taxpayer** owes for the **year**:

* the income tax of §1 (always, for an individual), plus
* the excise tax of §3301 (6% of the wages the taxpayer paid, if the taxpayer is an employer).

Each tax is rounded to whole dollars (halves up) and the two are added. Nothing is
taken from outside the statutes in `statute.md`; where the statutes are silent the
model says so below.

Only the first three keys are required. Everything not said is "no" / zero / absent.
Names are free text but must be spelled the same everywhere. Amounts are numbers of
dollars (cents allowed). Dates are `"YYYY-MM-DD"` strings.

## A complete example

(Case 3 of the examples: widow with a son, 2017. It lives in `examples/ex3.json`.)

```json
{
  "taxpayer": "Alice",
  "year": 2017,
  "people": [
    {"name": "Alice", "gross_income": 95129},
    {"name": "Bob", "died": "2015-03-15"},
    {"name": "Charlie", "born": "2000-07-05"}
  ],
  "marriages": [{"spouses": ["Alice", "Bob"], "on": "1994-11-23"}],
  "relations": [{"person": "Charlie", "is": "child", "of": "Alice"}],
  "households": [{"maintained_by": "Alice", "members": ["Alice", "Charlie"]}]
}
```

A case with wages (case 1, `examples/ex1.json`): Alice and Bob file jointly and Alice
paid 87 employees $5207 each in 2015:

```json
{
  "taxpayer": "Alice", "year": 2015,
  "marriages": [{"spouses": ["Alice", "Bob"], "on": "1992-02-03"}],
  "return": {"joint": true},
  "employees": [{"name": "staff_2015", "count": 87,
                 "payments": [{"year": 2015, "amount": 5207}]}]
}
```

## Top level

| key | meaning |
|---|---|
| `taxpayer` | name of the person whose tax is asked for (required) |
| `year` | the taxable and calendar year, e.g. `2019` (required) |
| `individual` | `false` if the taxpayer is not an individual (a company, say): then only the §3301 tax can apply. Default `true`. |
| `people`, `marriages`, `relations`, `households` | the family, below |
| `return` | how the taxpayer files, below |
| `employer`, `employees` | wages the taxpayer paid, below |
| `gross_income`, `earned_income` | shortcut for the taxpayer's own incomes (same as in `people`) |

## `people`

Everyone who matters. A name that appears elsewhere (marriages, relations,
households) but not here is a person with no further data.

```json
{"name": "Charlie", "born": "2000-07-05", "died": "...", "blind": false,
 "nonresident_alien": false, "gross_income": 0, "earned_income": 0,
 "joint_return": false, "child_age_ok": true,
 "qualifying_child_of_other_taxpayer": false}
```

| key | meaning |
|---|---|
| `born` | birth date, for the age test of a qualifying child (§152(c)(3): age under 25 and younger than the claimant) and for "65 before the close of the year". `age` (age at the close of the taxable year) may be given instead. **Never invent a date.** If the case gives no age for someone who could be a qualifying child, leave `born` out: the age test is then treated as *not met* and the trace says so (the person can still be a qualifying relative). If the case says the person is young (or old) without a date, give `child_age_ok` instead. |
| `child_age_ok` | `true` or `false`: the person is (or is not) younger than the claimant and under 25 at the close of the year, used when no `born`/`age` is known (§152(c)(3)). If given together with a date, it overrides the dates. |
| `qualifying_child_of_other_taxpayer` | `true`: the person is a qualifying child of some taxpayer who is not named in the case (for example, a child who lives with their own parents). Then they are nobody's qualifying relative (§152(d)(1)(D): "not a qualifying child of ... any other taxpayer"). Not needed when that other taxpayer is in the case with the relationship and household. |
| `died` | date of death. Decides marital status (§7703(a)) and "spouse died in either of the two preceding years" (§2(a)). |
| `blind` | blind at the close of the year (for a spouse who died in the year: blind at death). Matters for the taxpayer, and for the spouse on a joint return or on a separate return with a §151(b) exemption. |
| `nonresident_alien` | `true` (always), `false`, or a list of years in which the person was a nonresident alien at some time, e.g. `[2017, 2018]`. |
| `gross_income` | gross income for the calendar year `year` (default 0). Include what the person received from others, such as pay from an employer. **Any** amount of gross income, even one dollar, disqualifies a qualifying relative: §152(d)(1)(B) says "has no income" and has no exemption-amount threshold. A spouse with income gets no additional §151(b) exemption on a separate return. On a **joint return** the taxpayer's and spouse's incomes are added. |
| `earned_income` | earned income (only used for §63(c)(5), a dependent's standard deduction). Default: the gross income. |
| `joint_return` | this person made a joint return with *their own* spouse for the year: `true`, or `"refund_only"` if only to claim a refund. Matters for dependents (§152(b)(2), §152(c)(1)(E)). Not for the taxpayer: use `return.joint`. |

## `marriages`

```json
{"spouses": ["Alice", "Bob"], "on": "1998-02-03",
 "divorced": "2010-05-01", "separated": "2012-01-01"}
```

`on` is the wedding date. `divorced` is the date of a decree of divorce (the marriage is over).
`separated` is the date of a decree of separate maintenance (legally separated, §7703(a)(2): not
considered married, though still a spouse for §152(d)(2)(H)). A spouse's death is given on the
person (`died`), not here. List every marriage, also earlier ones. A person who remarried after a
spouse died is one whose later marriage has an `on` after that death.

Marital status is decided as of the close of the year, or as of the day a spouse died during the year
(§7703(a)(1)).

## `relations`

```json
{"person": "Charlie", "is": "child", "of": "Alice"}
```

means *Charlie is Alice's child*. State every relationship the statutes might use, from the point of
view of the person who might claim (usually the taxpayer). The inverse is added automatically
(`parent`, `ancestor`, `aunt_uncle` ↔ `child`, `descendant_of_child`, `niece_nephew`; `sibling`,
`stepsibling` are symmetric). Spouses come from `marriages`, not from here.

| `is` (synonyms) | statutes that use it |
|---|---|
| `child` (son, daughter) | §152(c)(2)(A), (d)(2)(A), §2(a)(1)(B) |
| `stepchild` (stepson, stepdaughter) | §2(a)(1)(B) only; to be a dependent a stepchild must live in the household all year (§152(d)(2)(H)) |
| `descendant_of_child` (grandchild, great-grandchild) | §152(c)(2)(A), (d)(2)(A) |
| `sibling` (brother, sister) | §152(c)(2)(B), (d)(2)(B) |
| `stepsibling` (stepbrother, stepsister) | same |
| `niece_nephew` (a son or daughter of a brother or sister) | §152(c)(2)(B), (d)(2)(E) |
| `descendant_of_sibling` (a more remote descendant of a sibling or stepsibling) | §152(c)(2)(B) |
| `parent` (father, mother) | §152(d)(2)(C), §2(b)(1)(B) |
| `ancestor` (grandparent, ...) | §152(d)(2)(C) |
| `stepparent` (stepfather, stepmother) | §152(d)(2)(D) |
| `aunt_uncle` (brother or sister of the parent) | §152(d)(2)(F) |
| `in_law` (son-, daughter-, father-, mother-, brother-, sister-in-law) | §152(d)(2)(G) |

A relationship may carry other keys, such as `"since": "2014-04-15"`; they are ignored. The statutes attach no date to a relationship (adoption, remarriage), and a "since" date is **not** a birth date: give birth dates on the people.

Anyone else can still be a dependent as a member of the household (§152(d)(2)(H)): just put them in a
household for the whole year and give them no income.

## `households`

Where people lived (their principal place of abode) and who paid for it. One entry per home; a
person lives in one home at a time.

```json
{"maintained_by": "Alice", "members": ["Alice", "Charlie"],
 "from": "2019-01-01", "to": "2019-12-31"}
```

| key | meaning |
|---|---|
| `members` | everyone who lived there, **including the person who keeps it up** if they live there. A member may be `{"name": "Dora", "from": "...", "to": "..."}` for part of the stay. |
| `from`, `to` | the period (default: the whole year `year`). Dates outside the year are cut off. |
| `maintained_by` | the person who furnishes all (more than half of) the cost of keeping up the home. |
| `cost_percent` | instead of `maintained_by`: `{"Alice": 60, "Bob": 40}`, the percent of the cost each person furnished. Someone "maintains" the home only if over 50. |

Used for: same abode for more than half the year (§152(c)(1)(B)), the household of §152(d)(2)(H) (the
whole year), keeping up a home for the whole year (§2(a)(1)(B), §2(b)(1)(B)) or for more than half the
year (§2(b)(1)(A), §7703(b)(1)), and the spouse's absence in the last 6 months (§7703(b)(3)). A parent
who lives elsewhere but whose household the taxpayer pays for (§2(b)(1)(B)) is a household of its own
with `maintained_by` the taxpayer and the parent as the only member.

## `return`

```json
{"joint": true, "itemize": false, "itemized_deductions": 0,
 "deductions_for_agi": 0, "spouse_itemizes": false}
```

| key | meaning |
|---|---|
| `joint` | the taxpayer makes a single return jointly with the spouse (§1(a)(1)). Default `false`: a married taxpayer files a separate return (§1(d)). A joint return is impossible if either spouse is a nonresident alien (§2(a)(2)(B)); the model then treats it as separate. |
| `itemize` | `true`: the taxpayer elects to itemize (§63(a)). `false` or absent: takes the standard deduction (§63(b)). `"if_better"`: the case gives itemized deductions but does not say whether the taxpayer elects; the taxpayer itemizes only if the itemized deductions (after §68) exceed the standard deduction, and the trace shows both. |
| `itemized_deductions` | the itemized deductions otherwise allowable (§63(d)). Needed if `itemize` is `true` or `"if_better"`. |
| `deductions_for_agi` | deductions allowable in arriving at adjusted gross income (default 0). AGI = gross income − these. |
| `spouse_itemizes` | the spouse itemizes (§63(c)(6)(A)). Only the fact matters; the spouse's amount is not needed. |

These keys may also be written at the top level of the case (`joint_return` for `joint`).

## `employer` and `employees`

Only needed if the taxpayer paid wages (§3301 tax). The taxpayer is an employer if the statutes say so
(§3306(a)); the model works that out from the payments.

```json
"employer": {
  "kind": "private",
  "american": true,
  "weeks": [{"year": 2015, "weeks_with_an_employee": 12,
             "weeks_with_5_agricultural_employees": 0}]
}
```

| key | meaning |
|---|---|
| `kind` | what the employer is, for the exceptions of §3306(c): `private` (default), `us_government`, `state` (or a political subdivision), `foreign_government`, `international_organization`, `school` (school, college or university), `hospital`, `nurses_training_school`. |
| `american` | an American employer (matters for service abroad, §3306(c)(B)). Default `true`. |
| `weeks` | for the "10 days, each in a different calendar week" tests of §3306(a)(1)(B), (a)(2)(B), (c)(1)(A)(ii), per calendar year: the number of different calendar weeks in which, on some day, the employer employed at least one individual in employment (not counting domestic service), and the number of weeks with at least 5 agricultural employees. 10 or more satisfies the test. Years not listed count as 0. |

Employees are listed in groups; every employee in a group is paid the same.

```json
{"name": "staff", "count": 87,
 "born": "1990-01-01", "died": "...", "us_citizen": true,
 "relationship_to_employer": "child",
 "statuses": ["student", {"status": "jail", "from": "2015-01-24", "to": "2019-05-05"}],
 "service": "general", "place": "us", "medium": "cash",
 "payments": [
   {"year": 2019, "amount": 5207, "date": "2019-06-30",
    "service_from": "2019-05-06", "service_to": "2019-12-31"}
 ]}
```

| key | meaning |
|---|---|
| `name` | label used in the output (default `employees1`, ...). |
| `count` | how many employees are exactly like this group (default 1). The $7,000 limit is applied to each. |
| `born` | birth date. Needed only with `relationship_to_employer: "child"`. |
| `died` | date of death. Needed only for payments to a survivor or estate. |
| `us_citizen` | citizen of the United States (default `true`). |
| `relationship_to_employer` | `child` (the employee is the employer's son or daughter; excepted while under 21, §3306(c)(5)(B)), `parent` (the employer is the employee's son or daughter, §3306(c)(5)(A)), or `spouse` (§3306(c)(5)(A)). |
| `statuses` | facts about the employee while serving. Strings or objects with optional `from`/`to` dates (default: always). A status counts for a payment only if the whole service period lies inside it. Names: `committed_to_penal_institution` (also `jail`, `prison`), `student_of_employer` (`student`: enrolled and regularly attending classes at the employing school), `spouse_of_student_of_employer`, `patient_of_employer` (a patient of the employing hospital), `student_nurse` (enrolled and regularly attending a nurses' training school), `h2a_alien` (an alien admitted for agricultural labor under INA §214(c) and §101(a)(15)(H)). |
| `service` | `general` (default), `agricultural`, or `domestic` (in a private home, local college club, or local chapter of a college fraternity or sorority). A payment may override it. |
| `place` | `us` (default), `outside_us`, or `contiguous_country` (outside the US in a contiguous country with which the US has an unemployment-compensation agreement). A payment may override it. |
| `medium` | `cash` (default) or `other` (benefits, goods). A payment may override it. |
| `payments` | one entry per payment (below). |

Each payment:

| key | meaning |
|---|---|
| `year` | the calendar year it was **paid** (required). Wages count in the year paid (§3301). Payments of the year before `year` (and earlier ones) are used only for the "preceding calendar year" tests. |
| `amount` | dollars paid **to each** employee of the group. |
| `date` | date paid, only to order payments within a year for the $7,000 limit. Otherwise the order of the list is used. |
| `service_date`, or `service_from` and `service_to` | when the service was performed (default: the date paid, else all of `year`). Split a payment that covers a time when a status starts or stops, as in the jail example. |
| `kind` | `remuneration` (default), `sickness_accident_plan`, `death_plan`, or `termination_plan` (payment on termination of employment). `sickness_accident_plan` is for payments for sickness or accident *disability* (and the premiums or fund contributions that provide them), §3306(b)(2)(A). Payments for health or hospital insurance or into a retirement fund are `remuneration`: the statutes list no exclusion for them. Payments for someone who is not the taxpayer's employee (a retired parent's insurance) are not remuneration for employment: leave them out. |
| `under_employer_plan` | paid under a plan the employer set up for employees (default `true`; needed for the three plan kinds to be excluded from wages). |
| `termination_reason` | for `termination_plan`: `death` or `disability_retirement` (excluded from wages by §3306(b)(10) unless `would_have_been_paid_anyway`). Any other reason, such as `retirement` for age, is not excluded: the payment is wages. |
| `would_have_been_paid_anyway` | the payment would have been made even without the termination (default `false`). |
| `payee` | `employee` (default) or `survivor_or_estate` (excluded when paid after the calendar year in which the employee died, §3306(b)(15); needs `died`). |
| `not_in_course_of_employers_business` | service not in the course of the employer's trade or business (with `medium: other`, §3306(b)(7)). |
| `medium`, `service`, `place` | override the group's values. |

## What the model decides, and how

The output lists the decisions with why trees; the rules are named after the subsections they apply.

* `married` / `married_individual` / `unmarried_individual` / `living_apart_unmarried`: §7703.
* `qualifying_child`, `qualifying_relative`, `dependent`: §152, for every pair of people in the case.
* `surviving_spouse` (§2(a)), `head_of_household` (§2(b)), `filing_status` (§1(a)-(d)).
* `takes_standard_deduction`, `basic_standard_deduction`, `additional_amount`, `standard_deduction_zero`: §63.
* `exemption_for`, `exemption_amount_zero`: §151.
* `excepted_from_employment`, `in_employment`, `wage_exclusion`, `wage_remuneration`, `employer`,
  `wages_taxed`: §3301, §3306.

## Readings of the statutes where the text leaves room

These are choices the model makes; they are all stated in the trace or the rule names.

* **Rounding.** Amounts are exact; each tax is rounded to the nearest whole dollar (half up), then
  the income tax and the §3301 tax are added. Taxable income is never below zero.
* **Joint return.** Both spouses are "the taxpayer" on a joint return (§1(a)(1) taxes *every*
  married individual who makes it). So each spouse has the exemption of §151(b), first clause, and
  an exemption is allowed for each dependent of either spouse, once (§151(c)). Each spouse also has
  the additional standard deduction for their own age and blindness (§63(f)(1)(A), (2)(A)). The
  additional exemption for a spouse and the additional amounts for a spouse (§63(f)(1)(B), (2)(B))
  belong to *separate* returns only. The incomes of both spouses are added, and the amount asked
  for is the tax on the joint return as a whole: the statutes have no rule that splits it between
  the spouses, so the model does not.
* **"Maintains a household."** Needs the home to be the person's own home (for §2(a), §2(b)(1)(A)) and
  over half of its cost furnished by the person. "For the taxable year" (§2(a)(1)(B),
  §2(b)(1)(B), §152(d)(2)(H)) is read as the whole year; "more than one-half" as more than half the
  days.
* **"Entitled to a deduction" under §151.** Where §2(a)(1)(B)(ii), §2(b)(1) or §7703(b)(1) require
  that the taxpayer be entitled to a deduction under §151 for a person, a dependent counts even when
  the exemption amount is zero (2018-2025, §151(d)(5)) or fully phased out (§151(d)(3)).
* **Deductions the statutes do not give.** The statutes in `statute.md` allow no deduction for wages
  or other payments to employees, and none for support. Enter only the `deductions_for_agi` and
  `itemized_deductions` that the case states. There is no support test for a qualifying relative.
* **No standard deduction when itemizing.** Itemizers get `itemized_deductions` (reduced by §68 in
  years when it applies) instead of the standard deduction.
* **Qualifying child.** `child` does not include a stepchild. Age is "younger than the claimant and
  under 25 at the end of the year".
* **Circular claims.** If two people could each be the other's dependent, a qualifying child's claim
  beats a qualifying relative's, then an older claimant's beats a younger one's; otherwise neither
  may claim (§152(b)(1)).
* **Employer.** §3306(a)(1) (wages of $1,500, or 10 weeks) covers wages for all services but domestic
  service; (a)(2) agricultural wages; (a)(3) domestic wages. An employer only under (a)(3) pays the
  tax on domestic wages only (§3306(a)(4)). The $7,000 limit is per employee, per year, over all
  payments in the order dated, counting only remuneration that is not excluded by §3306(b)(2),
  (7), (10), (11), (15).
