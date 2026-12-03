# Input format for `tax.py`

    python3 tax.py case.json

Output: one trace line per step, `[<section>] explanation`, and a last line `= <tax in whole dollars>`.
The tax is (income tax under §1) + (employer excise tax under §3301), added and then rounded once
to whole dollars (half up). Bad input gives `input error: ...` on stderr and exit code 2; unknown keys
only give a warning on stderr (so check for typos). Run `./run_examples.sh` to check the examples.

All dates are `"YYYY-MM-DD"` (also accepted: `"Feb 3rd, 1992"`, `"3 February 1992"`, `"2/3/1992"`).
All money is a number (or a string like `"$5,207"`). Booleans default to `false` unless stated.
The taxable year is the calendar year `year`. Everything is about **the taxpayer** (the person the
question asks about); facts about other people are given under `people`.

## Top level

| key | meaning |
|---|---|
| `year` (required) | the tax year asked about (also the §3301 calendar year); any positive integer (for a year after 9999 the year's boundaries are clamped to 9999, so every dated fact is earlier than the year; only year-numbers matter there: the "two preceding years", "preceding calendar year", 2018–2025 rules) |
| `taxpayer` (required) | name of the person asked about (a key of `people`) |
| `people` | `{name: person}` – everyone who matters (taxpayer, spouses, children, relatives) |
| `marriages` | list of marriages |
| `filing` | return/deduction choices |
| `household` | facts about the taxpayer's household |
| `employer` | facts about the taxpayer as an employer |
| `wages` | list of payments the taxpayer made to workers (for §3301/§3306) |
| `taxpayer_type` | `individual` (default), `estate`, `trust`, `common_trust_fund`, `partnership`. For the non-individuals §1 imposes no tax (standard deduction is zero, §63(c)(6)(D)); §3301 still applies |
| `include` | `["income","employer"]` (default both). Use `["income"]` or `["employer"]` if the question asks only about one tax |
| `description`, `question`, `expected`, `note` | free text, ignored |

## `people.<name>`
All keys optional.

| key | meaning |
|---|---|
| `birth` | date of birth. Used for age tests (qualifying child under 25 and younger than taxpayer; age 65; child under 21 employee). Alternative: `age_at_year_end` (integer). **Optional**: if the dependent's own age is unknown he/she is assumed under 25 (trace line `152(c)(3)`); if the taxpayer's or the dependent's age is unknown the dependent is assumed younger than the taxpayer, and the taxpayer under 65. Give ages whenever the case does: an assumed age can make a person with income a qualifying child |
| `death` | date of death |
| `relation` | relation **to the taxpayer** (only for non-taxpayers; spouses are described by `marriages`). Work out the relation to the taxpayer from the chain given in the case (the son of the taxpayer's brother → `child_of_sibling`; the taxpayer's father's brother → `aunt_uncle`; the taxpayer's grandmother → `ancestor`); the statutes only ever look at the relation to the taxpayer: `child` (son, daughter, adopted), `stepchild`, `grandchild` (any descendant of a child), `sibling`, `stepsibling`, `child_of_sibling` (niece/nephew), `descendant_of_sibling` (more remote descendant of a sibling), `descendant_of_stepsibling`, `parent`, `ancestor` (grandparent etc.), `stepparent`, `aunt_uncle` (sibling of a parent), `in_law` (son/daughter/father/mother/brother/sister-in-law), `other`. Common words (`son`, `mother`, `niece`, …) are accepted |
| `relation_to_spouse` | joint return only: the relation to the taxpayer's **spouse** if it differs from `relation` (e.g. the spouse's own child is `stepchild` of the taxpayer). Default: same as `relation` |
| `abode_with_spouse` | joint return only: same format as `abode`, for the spouse's household (e.g. a child who lived only with the husband: `abode` false, `abode_with_spouse` true). Default: same as `abode` |
| `abode` | the person's principal place of abode is the taxpayer's household: `true` (all the year, while alive), `false`, a number of days in the year, or a list of periods `[{"from":"2019-03-01","to":"2019-12-31"}]` (missing `from`/`to` = start/end of the year) |
| `member_of_household` | default `true`; only used for §152(d)(2)(H) |
| `gross_income` | the person's gross income for the year (number). The statutes do not define gross income, so it is never computed from wages: state it. Used for the taxpayer's AGI (and the spouse's on a joint return), for "no gross income" spouse (§151(b)) and "no income" relative (§152(d)(1)(B)) |
| `earned_income` | for the §63(c)(5) dependent limit (default: `gross_income`) |
| `agi_deductions` | deductions allowed in arriving at AGI (summed for both spouses on a joint return) |
| `blind` | blind at close of year (for a spouse who died in the year: at death) |
| `nonresident_alien` | `true`, or a list of years `[2015, 2016]` in which the person was a nonresident alien at any time |
| `dependent_of_another` | a deduction under §151 is allowable to another taxpayer for this person (§151(d)(2), §63(c)(5), §152(b)(1), §151(b)) |
| `qualifying_child_of_other_taxpayer` | the person is a qualifying child of another taxpayer (§152(d)(1)(D)) |
| `filed_joint_return` | the person filed a joint return with their own spouse: not a dependent (§152(b)(2)) and not a qualifying child (§152(c)(1)(E)) |
| `joint_return_only_for_refund` | with `filed_joint_return`: the joint return was filed only for a claim of refund (§152(c)(1)(E) exception). The person is still not a dependent (§152(b)(2) has no exception) but remains a *qualifying child* for §2(b)(1)(A)(i), so can make the taxpayer a head of household unless `married_at_close` |
| `married_at_close` | the (child) person is married at the close of the year (§2(b)(1)(A)(i)(I); only matters together with `joint_return_only_for_refund`) |
| `itemizes` | the person itemizes (matters for a spouse: §63(c)(6)(A)) |
| `penal_commitments` | list of periods the person was committed to a penal institution (§3306(c)(21)) |

## `marriages`
`[{"spouses":["Alice","Bob"], "date":"1992-02-03", "ended":"2001-05-01", "legally_separated":"1999-01-01"}]`
`ended` (divorce/annulment) and `legally_separated` (decree of divorce or of separate maintenance) are optional.
Death of a spouse is given as the spouse's `death`, not here.

## `filing`
* `joint`: the taxpayer makes a joint return with the spouse (default false; ignored if not married or a spouse was a nonresident alien).
* `deduction`: `"standard"` (default) or `"itemized"`; with `"itemized"` give `itemized_deductions` (before §68).
* `agi_deductions`: deductions in arriving at AGI (added to the people's own `agi_deductions`).
* `adjusted_gross_income`: optional override of AGI.

## `household`
* `taxpayer_furnishes_over_half_cost` (default **false**): the taxpayer maintains the household (over half of its cost) — needed for surviving spouse (§2(a)), head of household (§2(b)) and §7703(b).
* `spouse_absent_last_6_months` (default false): spouse not a member of the household during the last 6 months (§7703(b)).

## `employer`
* `kind`: `private` (default), `us_government`, `state`, `foreign_government`, `international_organization`, `school`, `hospital`, `nurses_training_school` – who the taxpayer is as employer (decides the §3306(c) exceptions). Can be overridden per payment with `employer_kind`.
* `american` (default true): American employer (§3306(c)(B)).
* `days`: `{"2015": {"days_with_employee": 12, "days_with_5_agricultural": 0}}` — the largest number of days, each in a different calendar week, on which the taxpayer employed ≥1 individual (domestic service not counted) / ≥5 individuals in agricultural labor. Give years Y and Y-1; missing = 0.

## `wages` (payments made by the taxpayer to workers)
Include the year Y-1 (and Y-2 if agricultural/domestic) lines too: they feed the "preceding calendar year" tests. Lines for later years are ignored.

| key | meaning |
|---|---|
| `date` or `year` | when paid (a `year` alone means 31 December; give `date` if age/commitment during the year matters) |
| `service_date` | date the service was performed, if different (used for age and penal-commitment tests) |
| `amount` | amount **per individual** (cash value if non-cash) |
| `count` | number of identical individuals (default 1) |
| `employee` | an id/name. Lines with the same id and year are the same individual(s) and share the $7,000 limit of §3306(b)(1). If it is a name in `people`, birth, relation, death and `penal_commitments` are taken from there. Without it each line is separate individual(s) |
| `medium` | `cash` (default) or `other` |
| `service` | `general` (default), `agricultural`, `domestic` (domestic service in a private home / college club / fraternity chapter) |
| `location` | `us` (default), `outside_us`, `contiguous_country_with_agreement`. Outside the US also needs `employee_us_citizen: true` (and an American employer) |
| `is_employee` | default true (false = independent contractor) |
| `employee_relation` | to the taxpayer: `none`, `spouse`, `parent`, `child` (derived from `people` when `employee` is a person). Child needs `employee_age`/`employee_birth`/person `birth` |
| `employee_age`, `employee_birth` | for the "child under 21" test |
| `employee_is_student`, `employee_is_spouse_of_student` | school employer, §3306(c)(10)(A) |
| `employee_is_patient` | hospital employer, (10)(B) |
| `employee_is_student_nurse` | hospital/nurses' training school, (13) |
| `employee_committed_to_penal_institution` | override of the person's `penal_commitments` |
| `alien_h2a` | agricultural labor by an H-2A-type alien, (c)(1)(B) |
| `service_in_course_of_business` | default true; `false` + `medium: other` ⇒ excluded, §3306(b)(7) |
| `payment_type` | `remuneration` (default; this also covers a bonus, retirement-plan contribution or health-insurance premium paid to a current or former employee, which no listed exclusion covers, and a payment made after the employment ended), `disability_plan` (§3306(b)(2)(A)), `death_plan` ((2)(C)) — both excluded if `plan_generally` (default true); `termination_payment` (§3306(b)(10)) with `termination_reason` `death`/`disability_retirement` (any other reason, e.g. `retirement` at 65, is not excluded: ordinary wages), `plan_generally`, `would_have_been_paid_anyway` |
| `payee` | `employee` (default) or `survivor_or_estate` (excluded if paid after the year of the employee's death, §3306(b)(15); give `employee_death_year` or the person's `death`) |
| `payer` | default the taxpayer; lines paid by someone else are ignored |

## Reading choices made where the statutes are silent
* Joint return: each spouse counts as a "taxpayer", so both get the personal exemption and the aged/blind additions (a spouse's own exemption is zero if `dependent_of_another`). On separate returns the spouse gets the exemption and aged/blind additions only if §151(b) allows (no gross income, not a dependent of another).
* "Entitled to a deduction under §151" for a dependent holds even in 2018–2025 when the exemption amount is zero.
* Joint return, dependents: because each spouse is a "taxpayer" on a joint return, a person who is a dependent of **either** spouse is an exemption on the joint return (trace lines tagged "as a dependent of the spouse"). The spouse's side is tested with `relation_to_spouse`, `abode_with_spouse` (defaults: the taxpayer's values) and the spouse's age.
* No support test: the statute text has no §152(d)(1)(C), so a qualifying relative needs only the relationship, "no income" (`gross_income` of 0 – any income at all fails (d)(1)(B), not only income above the exemption amount) and not being a qualifying child of anybody. Unstated income is taken as none.
* §152(b)(2) says a person who made a joint return is not a dependent (no refund exception in the text).
* §2(a)(1)(B), §2(b)(1)(B) and §152(d)(2)(H) ("for the taxable year") need the abode for the whole time the person was alive in the year; §152(c)(1)(B) and §2(b)(1)(A) need more than half of the year.
* §7703(b) is applied to the provisions that refer to section 7703 (rates §1, §63(f)(3), §68(b)); §2(b) uses its own rule in §2(b)(2). A head of household is taxed under §1(b) even if the spouse is a nonresident alien.
* Health insurance, retirement contributions and similar payments: the statute lists only sickness/accident disability and death plan payments (§3306(b)(2)(A), (C)), so other payments are wages if they are remuneration for employment; a payment that is not remuneration for any service (e.g. a premium for someone who never worked for the taxpayer) is simply left out of `wages`.
* Negative taxable income is 0. §68 and exemptions follow the 2018–2025 rules in the statutes.
* §3306(a): employer status is tested per kind of service: wages (other than domestic) ≥ $1,500 or 10 days → all wages; agricultural ≥ $20,000 or 10 days of 5+ → all wages; domestic-only employers are taxed only on domestic wages. Employment of agricultural labor and domestic service follows §3306(c)(1), (2) using the cash remuneration lines of year and preceding year.
* Income tax and §3301 tax are summed (both are "tax" of the taxpayer); the employer tax uses only the taxpayer's own payments.

## Example (the first training case)
```json
{
  "year": 2015,
  "taxpayer": "Alice",
  "people": {"Alice": {}, "Bob": {}},
  "marriages": [{"spouses": ["Alice", "Bob"], "date": "1992-02-03"}],
  "filing": {"joint": true, "deduction": "standard"},
  "wages": [
    {"employee": "employees-2015", "count": 87, "year": 2015, "amount": 5207},
    {"employee": "employees-2016", "count": 70, "year": 2016, "amount": 6341}
  ]
}
```
→ `= 27181` (87 × 5,207 = 453,009 wages × 6% = 27,180.54; income tax 0). More cases in `examples/`
(`ex2.json` surviving spouse with a child; `ex3.json` surviving spouse with exemptions; `ex4.json`
no tax).
