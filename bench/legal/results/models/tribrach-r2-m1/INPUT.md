# Writing a case (input format)

A case is one JSON file. Run it with

```
./why case.json            # decisions with why trees, then the amount with a trace
./why case.json facts      # the facts the case turned into
./why case.json whynot head_of_household Alice
```

The answer is the **total tax of the `taxpayer` for `year`**: the income tax under §1
on the taxpayer's return, plus the employer excise tax under §3301 on wages the taxpayer
paid as an employer. If the story is about someone else's tax, make that person the
`taxpayer`. A misspelled or unknown field is an error (so a typo cannot silently change the
answer). Any object may carry a `"note"`, `"comment"` or `"description"` string, which is ignored.

Dates are `"YYYY-MM-DD"`. Money is a number of dollars (cents allowed). Everything is a
calendar-year taxable year: `year` is the taxable year *and* the calendar year of §3301.

## Example (the training case "surviving spouse, 2019")

> Alice and Bob got married on Feb 3rd, 1998, and have a son Charlie, born April 1st, 1999.
> Bob died on Jan 1st, 2017. In 2019, Charlie lives at the house that Alice maintains as her
> principal place of abode. Alice's gross income for the year 2019 is $236422. Alice takes
> the standard deduction. *How much tax does Alice have to pay in 2019?*

```json
{
  "taxpayer": "Alice",
  "year": 2019,
  "people": [
    {"name": "Alice", "gross_income": 236422},
    {"name": "Bob", "died": "2017-01-01"},
    {"name": "Charlie", "born": "1999-04-01", "parents": ["Alice", "Bob"]}
  ],
  "marriages": [{"spouses": ["Alice", "Bob"], "date": "1998-02-03"}],
  "households": [{"maintained_by": "Alice", "members": ["Alice", "Charlie"]}]
}
```

Output: Alice is a surviving spouse (§2(a)), §1(a)(2) applies, standard deduction
2 × $12,000 (§63(c)(2)(A), (c)(7)), exemption amount zero (§151(d)(5)), taxable income
$212,422, tax $62,000.42, rounded: **62000**. More cases: `examples/` (the four training
cases, with their original text in `description`) and `tests/` (about 40 further cases, with
hand-worked answers in `tests/expected.txt`). `./check.sh` runs all of them.

## Top level

| field | meaning |
|---|---|
| `taxpayer` | name of the person whose tax is asked (required) |
| `year` | the taxable year (required) |
| `people` | everybody the story mentions who has facts attached (see below) |
| `marriages` | each couple once |
| `relations` | family relations not already given by `parents` |
| `households` | who lives where, and who pays for the home |
| `payments` | remuneration paid to employees (for the §3301 tax and §3306) |
| `employment_days` | "employed N people on D days in different weeks" facts for §3306(a) |
| `options` | `{"section_7703_b": false}` switches §7703(b) off (default on, see below) |
| `question`, `expected_tax` | ignored; for your own notes |

A name that appears only in a marriage, relation or household (not in `people`) becomes a
person with no other facts, so `people` is only needed for people with attributes.
Names are case-sensitive and must be used identically everywhere.

## `people`

Every field except `name` is optional. Anything not stated is *not* assumed to be true:
no income, not blind, not a nonresident alien, does not itemize, does not file jointly,
no date of birth.

| field | meaning |
|---|---|
| `name` | required, unique |
| `kind` | `individual` (default), `estate`, `trust`, `common_trust_fund`, `partnership`, `corporation`, `other`. A non-individual has no §1 tax (zero standard deduction under §63(c)(6)(D)) |
| `born` | date of birth. Needed for age tests (65 or older, under 25, younger than the taxpayer, under 21) |
| `age` | alternative to `born`: whole years of age at the close of the taxable year |
| `died` | date of death. A death in the taxable year or one of the two years before it matters (§7703(a), §2(a)) |
| `blind` | blind at the close of the year (at the time of death if the spouse died in the year), §63(f)(2) |
| `nonresident_alien` | `true` (all years), or a list of years in which the person is a nonresident alien at any time, e.g. `[2015]` |
| `gross_income` | gross income for the taxable year. **For a joint return, put each spouse's own income on that spouse; the model adds them** |
| `other_income` | income that is not gross income (e.g. tax-exempt); it only matters for the "no income" tests of §152(d)(1)(B) and §151(b) |
| `earned_income` | earned income (§63(c)(5)); defaults to `gross_income` |
| `above_the_line_deductions` | deductions used to arrive at AGI (§63(d)(1)); AGI = gross income minus this |
| `adjusted_gross_income` | states AGI directly; overrides the line above |
| `itemizes` | elects to itemize (default: takes the standard deduction) |
| `itemized_deductions` | total itemized deductions before the §68 limit (summed over both spouses on a joint return) |
| `files_joint_return` | a joint return is made with the spouse. Set it on either spouse. It needs a marriage in force at some time in the year; it is ignored if a nonresident alien is involved (§2(a)(2)(B)) |
| `joint_return_only_for_refund` | the joint return was only to claim a refund (§152(c)(1)(E)) |
| `us_citizen` | citizen of the United States (only matters for work abroad, §3306(c)(B)) |
| `penal_commitments` | list of `{"from": date, "to": date}` (missing `to` = still committed) |
| `parents` | names of the person's parents: shorthand for `child` relations |
| `dependent_of_another_taxpayer` | someone not in the case may take a §151 deduction for this person (§152(b)(1), §63(c)(5), §151(d)(2)) |
| `qualifying_child_of_another_taxpayer` | this person is a qualifying child of someone not in the case (§152(d)(1)(D)) |

## `marriages`

```json
{"spouses": ["Alice", "Bob"], "date": "1998-02-03",
 "divorce": "2010-05-01", "separate_maintenance": "2014-02-02"}
```

`date` (default: long ago), `divorce` and `separate_maintenance` (dates of the decree) are
optional. Death is given on the person (`died`). A decree of divorce or of separate
maintenance means the couple is not married from then on (§7703(a)(2)). List each couple
once; list a later marriage (remarriage) as another entry with other spouses.

## `relations` and `parents`

`{"person": "Charlie", "is": "child", "of": "Alice"}` means *Charlie is Alice's child*.
An optional `"since": "YYYY-MM-DD"` says when the relationship began ("Bob has been Alice's father since
1978-04-15"). The statutes put no time condition on a relationship and derive no age from it, so a `since` on or
before the last day of the taxable year changes nothing, and a relationship that begins after the taxable year
(an adoption next year) does not exist in it. `since` is **not** a birth date; give `born` for that.

| `is` | meaning (also accepted: gendered words) |
|---|---|
| `child` (`son`, `daughter`) / `parent` (`father`, `mother`) | child of / parent of. Adopted children: use `child` |
| `stepchild` / `stepparent` | derived automatically from a marriage and the spouse's child; state it only if there is no marriage entry |
| `sibling` (`brother`, `sister`), `stepsibling` | siblings are also derived from a shared parent |
| `grandchild`, `descendant` / `grandparent`, `ancestor` | chains of `child` give these automatically |
| `niece_nephew`, `aunt_uncle` | child of a sibling / sibling of a parent |
| `in_law` (`son_in_law`, `daughter_in_law`, `father_in_law`, `mother_in_law`, `brother_in_law`, `sister_in_law`, `parent_in_law`, `child_in_law`, `sibling_in_law`) | an in-law of the taxpayer; also derived from marriages |
| `other`, `unrelated`, `cousin`, `friend`, `roommate`, `none` | no statutory relationship |

Any other value is an error. Marriage is **not** a relation: use `marriages`.

## `households`

One entry per home. The model counts days from this, so a person who moved is a member of
two households with dates.

```json
{"maintained_by": "Alice",
 "members": ["Alice", {"person": "Charlie", "from": "2019-03-01", "to": "2019-12-31"}],
 "from": "2019-01-01", "to": "2019-12-31"}
```

* `members`: names (present for the whole household period) or `{person, from, to}`.
  `from`/`to` of the household default to "always"; everything is clipped to the taxable year.
  Members share a principal place of abode on the days they are both members.
* `maintained_by`: the one person who furnishes **over half of the cost** of maintaining
  the household during the year (§2(a)(1), §2(b)(1)). Leave it out if nobody does.
* `cost_shares` (instead of `maintained_by`): who furnishes how much of the cost, as numbers in any one unit
  (dollars or percent), e.g. `{"Alice": 60, "Bob": 40}` or `{"Alice": 40, "Bob": 40, "others": 20}`. Whoever
  furnishes **over half** of the total maintains the household; with an exact 50/50 split, or a three-way split with
  no majority, nobody does. Giving `maintained_by` as well is an error unless it names that person. Both fields
  are per household and per taxable year; if who pays changed from year to year, give one household per period.
* "The abode of X for more than one-half of the taxable year" means more than half of the
  year's days. "For the taxable year" means every day of the year on which the person was
  alive (so a child born or a parent who died during the year can still qualify).
* Write "Charlie lives with Alice, who maintains the house" as the example above. Write
  "Mom lives in a home Alice pays for" as `{"maintained_by": "Alice", "members": ["Mom"]}`
  (§2(b)(1)(B) does not need Alice to live there).
* A separated spouse who lives elsewhere: give him his own household, or none at all.

## `payments` (§3301, §3306)

Only the **taxpayer's own** payments as employer are taxed under §3301. A payment made by somebody else (the
hospital that paid the taxpayer, the State that employs her, a school where she is a student) can still be entered
with that `employer` (any label; it need not be a person) and the matching `employer_type` / `employee_status`; the
model then decides whether it is "employment" (`./why case.json whynot employment p1`) but it changes nothing in
the taxpayer's own tax. It is never needed to compute an employee's income tax: the statutes give no income
exclusion for such pay, so what the taxpayer received is simply part of her `gross_income`. A payment does
**not** by itself give the employee `gross_income`: if the employee is a person in the case, state his income on him
(this matters for the "no income" tests of §152(d)(1)(B) and §151(b)).

Each entry is remuneration paid by an employer to one employee, or to a group of identical employees.

```json
{"employer": "Alice", "employee": "farmhands", "count": 3, "amount": 9000, "year": 2016,
 "service": "agricultural"}
```

| field | meaning | default |
|---|---|---|
| `employer` | who paid | the taxpayer. Only the taxpayer's own payments are taxed |
| `employee` | name or group label. Payments with the same employer, employee label and year share one $7,000 base (§3306(b)(1)) | `employeeN` |
| `count` | number of employees who each received exactly this | 1 |
| `amount` | dollars paid **to each** employee (cash value if not cash) | required |
| `year` | calendar year in which it was **paid** (or give `paid`) | |
| `paid` | date paid; orders payments within a year for the $7,000 base | |
| `service_from`, `service_to` | dates the service was performed | the payment date, else the whole year |
| `service` | `general`, `agricultural` (agricultural labor), `domestic` (domestic service in a private home, local college club, or local chapter of a college fraternity or sorority) | `general` |
| `medium` | `cash` or `non_cash` | `cash` |
| `nature` | `pay` (ordinary remuneration), `sickness_accident_plan` (§3306(b)(2)(A)), `death_plan` (§3306(b)(2)(C)), `termination_plan` (payment on termination because of death or disability retirement, §3306(b)(10)), `survivor_payment` (to a survivor or estate, §3306(b)(15)) | `pay` |
| `under_plan_for_employees_generally` | the plan covers employees generally or a class | `true` |
| `would_have_been_paid_anyway` | for `termination_plan`: it would have been paid without the termination | `false` |
| `paid_after_calendar_year_of_death` | for `survivor_payment`; derived from the employee's `died` if omitted | |
| `in_course_of_trade_or_business` | `false` if the service is not in the course of the employer's trade or business (§3306(b)(7), with `non_cash`) | `true` |
| `location` | `united_states`, `abroad`, `contiguous_country_with_agreement` | `united_states` |
| `american_employer` | for work abroad (§3306(c)(B)) | `true` |
| `employer_type` | `private`, `us_government`, `state` (State or political subdivision), `foreign_government`, `international_organization`, `school` (school, college or university), `hospital`, `nurses_training_school` | `private` |
| `employee_status` | list of: `student` (enrolled and regularly attending classes at the *employing* school), `student_spouse` (spouse of such a student), `patient` (of the employing hospital), `student_nurse`, `h2a_alien` (alien admitted for agricultural labor under INA §§214(c), 101(a)(15)(H)), `us_citizen`, `committed_to_penal_institution` (when the service was performed), `spouse_of_employer`, `child_of_employer`, `parent_of_employer`, `under_21` | `[]` |

The last four statuses and `us_citizen` and the penal status are **derived** when the employee is
a person in the case: `spouse_of_employer` from a marriage in force when the service began,
`child_of_employer` / `parent_of_employer` from the relations, `under_21` from `born` (age when
the service began), penal status from `penal_commitments` that cover the whole service period,
`us_citizen` from the person. Use `employee_status` when the story does not give a person.
For work abroad `us_citizen` must be stated (it is not assumed); `american_employer` is assumed.

## `employment_days`

For the "10 days in different calendar weeks" tests of §3306(a)(1)(B), (a)(2)(B) and
§3306(c)(1)(A)(ii):

```json
{"employer": "Alice", "year": 2016, "days": 12, "employees": 5, "service": "agricultural"}
```

means: on each of `days` days, each in a different calendar week, the employer employed at
least `employees` individuals in `service` (`general` or `agricultural`; domestic is ignored
for these tests). Several entries for one employer and year are added up.

## How the model reads the statutes (choices the text leaves open)

1. **Rounding.** All arithmetic is exact. The total (income tax + employer tax) is
   rounded once, to the nearest dollar, half up (the training cases require rounding to the dollar).
   Taxable income is never negative.
2. **Joint return.** Each spouse is a "taxpayer" on a joint return, so a joint return has two
   exemptions (§151(b)) and each spouse gets his own aged/blind additional amounts (§63(f)(1)(A),
   (2)(A)). The spouse exemption of §151(b) (second clause) is for separate returns only.
3. **§7703(b)** (married individuals living apart) is applied wherever the statutes say "married
   individual (as defined in section 7703)". Switch off with `"options": {"section_7703_b": false}`.
4. **Head of household and a nonresident-alien spouse.** §2(b)(2)(B) makes the taxpayer unmarried
   for head-of-household status; §1(b) then applies instead of §1(d).
5. **Dependents.** A dependent has no dependents (§152(b)(1)); this is applied one level deep.
   A qualifying relative is a qualifying relative only if he is not a qualifying child of anyone.
   If a parent and child would each be the other's dependent, the qualifying-child claim wins.
   A person who was not alive in the taxable year is nobody's dependent. A married person who made a
   joint return is nobody's dependent (any joint return, even for refund only, §152(b)(2)).
   Missing birth dates: a descendant is assumed younger than his ancestor; for siblings give dates.
6. **Wages.** The $7,000 base is applied per employer, employee and calendar year across all kinds of
   service, in date order. "Wages" for the $1,500 test exclude domestic service (§3306(a)(1));
   the $20,000 agricultural test in (a)(2)(A) uses wages, while the $20,000 test in (c)(1)(A)(i) uses
   cash remuneration. An employer is taxed on wages of services for which he is an employer: general and
   agricultural wages if employer under (a)(1) or (a)(2); domestic wages if employer under (a)(3) (§3306(a)(4)).
   "This year or the preceding year" tests use the year the payment was made.
7. **Standard deduction and exemptions.** §63(c)(7) and §151(d)(5) are applied by taxable year (2018-2025:
   $12,000 / $18,000, exemption amount zero; §68 does not apply, §68(f)). Phase-out steps: 2 points for each $2,500
   (or fraction) of AGI over the §68(b) amount ($1,250 for married filing separately). A taxpayer for
   whom another taxpayer may take a §151 deduction has exemption amount zero (§151(d)(2)) and the
   §63(c)(5) limit on the basic standard deduction.
8. **Not modelled**: fiscal years and anything not in `statute.md`. A taxpayer who dies during the year is taxed
   for the year as if it ran to December 31: the statutes given have no short-year proration (the standard deduction,
   exemptions and aged/blind amounts are not prorated), and §7703(a)(1), §2(b)(2)(C) concern the death of the
   *spouse*. A surviving or deceased spouse's marital status is read as the statutes say (married as of death).
9. **A joint return is one tax.** §1(a)(1) imposes one tax on the combined taxable income of the couple; the model
   reports all of it for whichever spouse is the `taxpayer`. It does not split it between the spouses (the statutes
   give no rule for a split). Put each spouse's own income on that spouse.
10. **Provisions that `statute.md` leaves out are not applied.** In particular there is no support test for a
    qualifying child or qualifying relative (§152(c)(1)(D), (d)(1)(C) are absent from the text), no §3306(b)
    exclusion for retirement-plan contributions or employer-paid health insurance (only (b)(1), (2)(A), (2)(C), (7),
    (10), (11) and (15) are in the text), no child credit and no business-expense deduction for wages paid. So:
    payments by an employer into a retirement fund or for health insurance are remuneration "including benefits"
    (§3306(b)) and are entered as ordinary `payments` (the cash value; `medium` as the story says), and who pays
    for a dependent's support is not asked. Deductions the story gives are entered by the user (`itemized_deductions`,
    `above_the_line_deductions`); the model never deduces one.
11. **Unstated facts.** Nothing is assumed that the case does not say: no marriage, no income for anybody, nobody
    maintains a home unless `maintained_by` or `cost_shares` says so. A spouse or relative the story does not name
    is entered under any placeholder name (`"Spouse"`). A person with no `born` or `age` is not a qualifying child
    (the age test cannot be shown); if he has no income he can still be a qualifying relative, and if he is a
    descendant he is taken to be younger than his ancestor (reading 5).
12. **The 10-day tests** (§3306(a)(1)(B), (a)(2)(B), (c)(1)(A)(ii)) count days "each in a different calendar week".
    The model counts the `days` you give, so group the story's dates by calendar week yourself and give one `days`
    per week that has a day with enough employees.
