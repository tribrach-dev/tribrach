# Input format for `tax.py`

Run: `python3 tax.py case.json`. Output: one trace line per step, `[§…] …`, ending with `= <whole dollars>`.
The answer is **employer excise tax (§3301) + income tax (§1)** of the *taxpayer* (the person the question
asks about), for one calendar year, rounded half-up to whole dollars.

Unknown field names are reported as a warning and ignored (check spelling!). Everything is optional except `year`
(missing numbers = 0, missing flags = false). Dates: `"1992-02-03"`, `"Feb 3rd, 1992"`, `"February 3, 1992"`;
a bare year (`1992` / `"1992"`) means July 1 of that year. Money: numbers or `"$1,200"`.
`description`, `question`, `tax` (expected answer) and any `notes` fields are ignored.

## Top level

| field | meaning |
|---|---|
| `year` | the taxable/calendar year the tax is asked for (required) |
| `taxpayer` | the person asked about (object, below). Calendar-year taxpayer. |
| `marriages` | list of every marriage of the taxpayer (current, past, ended by death/divorce), see below |
| `files_jointly` | true if taxpayer and spouse make a single joint return for `year` |
| `relatives` | list of other people who may be dependents (children, parents, siblings, household members…) |
| `employer`, `employees` | only when the taxpayer paid wages to employees (§3301/§3306) |

## `taxpayer`

| field | default | meaning |
|---|---|---|
| `name` | "taxpayer" | |
| `type` | `"individual"` | anything else (`"estate_or_trust"`, `"partnership"`, …) is not taxed by §1 (employer tax still computed) |
| `birth_date` / `age_at_year_end` | – | used for age 65 (§63(f)) and "younger than taxpayer" (§152(c)(3)) |
| `blind` | false | blind at the close of the year |
| `nonresident_alien` | false | `true` = nonresident alien in every year; or a list of years, e.g. `[2015, 2016]` |
| `gross_income` | 0 | gross income for `year` (for a joint return the spouse's `gross_income` is added automatically) |
| `deductions_for_agi` | 0 | deductions used to arrive at AGI (§63(d)(1)) |
| `adjusted_gross_income` | gross − deductions_for_agi | override: the AGI of the return (the joint AGI if joint) |
| `earned_income` | = gross_income | only used if the taxpayer is a dependent of another (§63(c)(5)) |
| `is_dependent_of_another` | false | another taxpayer may claim the taxpayer under §151 |
| `maintains_household` | false | taxpayer furnishes over half the cost of the household in which his relatives live (default for every relative's `household_maintained_by_taxpayer`) |
| `deduction` | `"standard"` | `"standard"` or `"itemized"` |
| `itemized_deductions` | 0 | total itemized deductions (§63(d)) before the §68 reduction, if `deduction` = itemized |

## `marriages` (list)

Each entry: `{"spouse": {...}, "start_date", "death_date", "divorce_date", "legally_separated", "legal_separation_date", "spouse_absent_last_6_months"}`.

* `death_date`: when that spouse died. `divorce_date`: end of marriage by divorce/annulment.
* `legally_separated`: true if separated under a decree of divorce or separate maintenance (with `legal_separation_date`, or none = always).
* `spouse_absent_last_6_months`: true if the spouse was not a member of the household during the last 6 months of the year (§7703(b)).
* `spouse`: `name`, `birth_date`/`age_at_year_end`, `blind` (at close of year / at death), `nonresident_alien` (same meaning as taxpayer), `gross_income` (calendar year), `deductions_for_agi`, `is_dependent_of_another`, `itemizes_deductions`.

List every marriage, including a deceased spouse (needed for the surviving-spouse test, remarriage and the joint-return-in-death-year test).
Marital status is derived from the dates (§7703(a)): the marriage in force at 31 Dec of `year`; or, if a spouse died during `year`, the status at the time of death.

## `relatives` (list)

| field | meaning |
|---|---|
| `name` | |
| `relationship` | what this person is **to the taxpayer**: `son daughter child stepson stepdaughter stepchild grandson granddaughter grandchild descendant brother sister stepbrother stepsister nephew niece (child of a sibling) stepnephew stepniece grandnephew grandniece father mother grandfather grandmother ancestor stepfather stepmother uncle aunt son_in_law daughter_in_law father_in_law mother_in_law brother_in_law sister_in_law other` (`other` = unrelated / household member) |
| `birth_date` / `age_at_year_end`, `death_date` | needed for the qualifying-child age test (<25, and younger than taxpayer). If the taxpayer's birth is unknown, a descendant is assumed younger; or set `younger_than_taxpayer`. |
| `abode` | how long the person had the same principal place of abode as the taxpayer (in the household taxpayer maintains): `"none"`, `"half_or_less"`, `"more_than_half"`, `"entire_year"`. Alternatives: `abode_months` (number) or `lives_with_taxpayer: true` (= entire year). "Entire year" means the entire part of the year the person was alive. |
| `household_maintained_by_taxpayer` | taxpayer furnishes over half the cost of that household (default `taxpayer.maintains_household`) |
| `income` | the person's income for the calendar year (default 0; qualifying relative needs none) |
| `filed_joint_return` | `true`, `false`, or `"refund_only"` (a joint return filed only to claim a refund) |
| `married_at_year_end` | person is married at the close of the year |
| `qualifying_child_of_another_taxpayer` | person is a qualifying child of someone else (bars qualifying-relative status) |
| `was_taxpayer_spouse_during_year` | person was the taxpayer's spouse at some time in the year (bars §152(d)(2)(H)) |
| `member_of_taxpayer_household` | default true; needed with `entire_year` for §152(d)(2)(H) |
| `of` | `"taxpayer"` (default) or `"spouse"`. With `"spouse"` the entry is a relative of the **spouse** (relationship, birth date, abode, income are then all relative to the spouse, and the age test compares with the spouse). It counts only if `files_jointly` is true and the spouses make a joint return (both are taxpayers on it, §1(a)(1), §151(c)); otherwise it is ignored. List a person once: under the spouse whose dependent he is (a child who is a dependent of both spouses can stay under `taxpayer`). A relative of the spouse never makes the taxpayer a head of household/surviving spouse. If the person is a qualifying child of the *spouse*, list him here and do not set `qualifying_child_of_another_taxpayer`. |

The model decides itself who is a dependent (§152), a surviving spouse (§2(a)), a head of household (§2(b)),
the exemptions and the standard deduction; just describe the facts. A child's own "support" etc. is not in the statute and is not asked.
**Spouses are not listed as relatives** (use `marriages`).

## `employer` and `employees` (§3301, §3306)

All employees are employees of the taxpayer. `employer` (optional):
* `type`: `private` (default), `us_government`, `state_or_political_subdivision`, `foreign_government`, `international_organization`, `school_college_university`, `hospital`, `nurses_training_school`
* `american`: true (default) — American employer (for work outside the US)
* `employment_days`: for the day tests, per year: `{"2015": {"days_with_1_or_more": 12, "agri_days_5_or_more": 11, "agri_days_5_or_more_in_employment": 11}}`.
  `days_with_1_or_more` = number of days (each in a different calendar week) on which the taxpayer employed at least one individual in employment (not domestic or agricultural) — §3306(a)(1)(B). `agri_days_5_or_more` = days (different weeks) with at least 5 individuals in agricultural labor, counting H-2A aliens (§3306(c)(1)(A)(ii)); `…_in_employment` = same but only counting those in employment (§3306(a)(2)(B); defaults to the previous number).

`employees`: list of entries; one entry may stand for `count` identical people:

| field | default | meaning |
|---|---|---|
| `name`, `count` | 1 | |
| `category` | `general` | `general`, `agricultural` (agricultural labor), `domestic` (domestic service in a private home / local college club / local fraternity or sorority chapter) |
| `location` | `united_states` | `united_states`, `outside_us`, `contiguous_country_with_agreement` |
| `us_citizen` | false | (for work outside the US) |
| `is_employee` | true | false = not an employee (no employment) |
| `relationship_to_employer` | – | what the employee is to the taxpayer: `spouse`, `parent` (employer is his child), `child` (needs `birth_date`; under 21 at the payment `date`, or at 31 Dec of the payment year) |
| `relationship_start_date`, `relationship_end_date` | – | optional: when the spouse/parent/child relationship began/ended (e.g. marriage date). Used only with a payment's `service_from`/`service_to`: §3306(c)(5) excepts only service performed *while* the relationship existed; the payment is split pro rata by days of service. Without these dates the relationship is taken to hold for all the service. |
| `employer_type` | taxpayer's `employer.type` | per-employee override |
| `h2a_alien` | false | alien admitted for agricultural labor under INA 214(c)/101(a)(15)(H) |
| `student_of_employer_school`, `spouse_of_student_of_employer_school`, `patient_of_employer_hospital`, `student_nurse` | false | §3306(c)(10), (13) |
| `committed_periods` | – | list of `{"from","to"}` dates when committed to a penal institution (§3306(c)(21)); used with payment `date` |
| `death_date` | – | employee's death (for §3306(b)(15)) |
| `payments` | – | list of payments (below) |

Payment: `year` (calendar year paid), `amount`, `medium` (`cash` default, or `other` for non-cash, amount = cash value), `date` (optional), `service_from`/`service_to` (optional, period of the service; only used with the employee's relationship dates above), `while_committed` (true if the service was done while committed to a penal institution), `kind`:
* `remuneration` (default): ordinary pay (counts toward the $7,000 limit per individual per year)
* `sickness_accident_disability`, `death_benefit`: plan payments (§3306(b)(2)) (set `under_plan_for_employees` false if there is no plan)
* `termination_death_or_disability_retirement`: payment on termination because of death/disability retirement under a plan (§3306(b)(10)); `would_have_been_paid_anyway` true if it would have been paid without the termination
* `to_survivor_or_estate`: payment to a survivor/estate (excluded if made after the year the employee died, needs employee `death_date`)
* `not_in_course_of_trade_or_business`: true for non-cash remuneration for service outside the employer's trade or business (§3306(b)(7)).

Payments of years `year` and `year-1` are used (the employer tests look at the preceding year). Only `year` is taxed.
A person who worked for the taxpayer in two categories should be two entries.

## Interpretations the model makes (where the statute is silent)

* Tax = employer tax + income tax; rounding half-up of the sum.
* §3301 tax applies per category: general wages if employer under §3306(a)(1), agricultural if under (2), domestic if under (3) (§3306(a)(4)).
* On a joint return each spouse is a taxpayer: two personal exemptions, and each spouse's age/blindness adds to the standard deduction. On a separate return the spouse's exemption/additional amounts need a spouse with no gross income who is not a dependent (§151(b)).
* §7703(b) ("living apart") applies only to "provisions which refer to this subsection". It is applied to the provisions that refer to section 7703 (§1(c), §1(d), §63(c)/(f)/(g), §68(b), the §151/§63 spouse rules) but **not to §2(b)**, which never refers to §7703 and has its own status rules in §2(b)(2). A separate filer who is "not married" under §7703(b) therefore is taxed under §1(c) (standard deduction $3,000/$12,000, additional amounts $750), never as a head of household (unless another §2(b)(2) rule applies, e.g. a nonresident-alien spouse).
* A joint return is one tax on the joint taxable income (§1(a)); the model reports the whole amount as the tax of the taxpayer asked about (no allocation between spouses; the statute has none). Put the joint gross income under either spouse (the spouse's gross income is added), and relatives of the spouse with `"of": "spouse"`.
* The $20,000 agricultural threshold of §3306(a)(2)(A) counts "wages" as defined in §3306(b) (so each individual's pay is capped at $7,000), whereas the "employment" test of §3306(c)(1)(A)(i) counts cash "remuneration" (uncapped).
* "Entitled to a deduction under §151" = is a dependent (the exemption amount may be zero in 2018–2025).
* §2(a)/(b)(1)(B) "for the taxable year" abode = `entire_year`.
* Heads of household take priority over §1(d) when §2(b)(2) makes the person unmarried (nonresident-alien spouse).
* A non-individual (`type` ≠ individual) pays no §1 tax.
* Taxable income is not below zero.

## Example

(`examples/ex2.json`: Bob died in 2017, son Charlie lives with Alice in 2019 → surviving spouse, joint-rate table, standard deduction $24,000.)

```json
{
  "year": 2019,
  "taxpayer": {"name": "Alice", "gross_income": 236422, "maintains_household": true, "deduction": "standard"},
  "marriages": [
    {"spouse": {"name": "Bob"}, "start_date": "1998-02-03", "death_date": "2017-01-01"}
  ],
  "relatives": [
    {"name": "Charlie", "relationship": "son", "birth_date": "1999-04-01", "lives_with_taxpayer": true}
  ]
}
```

→ `= 62000`. An employer example (`examples/ex1.json`):
`"employees": [{"name": "2015 staff", "count": 87, "payments": [{"year": 2015, "amount": 5207}]}]`.
