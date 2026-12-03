# Input format for `tax.py`

Run: `python3 tax.py case.json` — prints one trace line per step (`[§<subsection>] ...`)
and a last line `= <tax in whole dollars>`. The tax is **income tax (§1) + employer
excise tax (§3301)** of the *taxpayer* (the person the question asks about), rounded once, at the
end, to the nearest dollar (halves up). Errors in the input are reported as `INPUT ERROR: ...`
(exit code 1). Unknown top-level keys produce a `WARNING` trace line and are ignored.

The statutes are applied literally; facts they do not mention (e.g. what counts as gross
income) must be supplied as numbers. The taxable year is the calendar year.

## Dates, amounts, booleans

* Dates: `"1992-02-03"` (preferred), also `"Feb 3rd, 1992"`, `"3 February 1992"`, `"2/3/1992"`;
  `"1992"` means 1 January 1992.
* Amounts: numbers or strings such as `"$1,200"`.
* A "period flag" is `true` / `false` or a list of `[start, end]` date pairs (`end` may be `null` = open).

## Top level

| key | meaning |
|---|---|
| `taxable_year` (or `year`) | **required**, e.g. `2019` |
| `taxpayer` | object, see below (`name` defaults to `"Taxpayer"`) |
| `people` | list of other persons (spouse, children, relatives, household members) |
| `marriages` | the taxpayer's marriages (see below) |
| `joint_return` | `true` if taxpayer and spouse make a single joint return (default `false`) |
| `adjusted_gross_income` | optional override of AGI |
| `deductions` | list of `{"amount": n, "type": "itemized" \| "above_the_line"}` (`above_the_line` = allowable in arriving at AGI, §63(d)(1)); default type `itemized` |
| `itemized_deductions`, `deductions_for_agi` | shortcuts: a total amount |
| `employer` | employer data for §3301 (omit if the taxpayer employs nobody) |
| `description`, `question`, `tax`, `comment` | ignored (documentation / expected answer) |

## `taxpayer`

`name`, `birth_date` (needed for age 65 and "younger than the taxpayer"; if only the age is known give `age_at_year_end`, or `age_65_or_older: true/false` — no invented birth date is needed), `blind` (bool),
`nonresident_alien` (bool, or list of years in which they were one), `gross_income`
(number; on a joint return the spouse's is added), `deductions_for_agi`, `earned_income`
(only for §63(c)(5); default = gross income), `itemizes` (bool: elects to itemize; default
`false` = standard deduction), `dependent_of_another` (bool: a deduction under §151 is
allowable to another taxpayer for them), `household_cost_share` (fraction 0–1 of the cost of
maintaining the household the taxpayer furnishes; default 1, noted as ASSUMED in the trace),
`spouse_not_in_household_last_6_months` (bool, §7703(b)), `type` (`"individual"` default;
`estate`, `trust`, `partnership` ... get no §1 tax).

## `people` (each entry)

| key | meaning |
|---|---|
| `name` | unique |
| `relationship` | to the taxpayer: `child` (son/daughter), `stepchild`, `descendant_of_child` (grandchild...), `sibling` (brother/sister), `stepsibling`, `niece_nephew`, `descendant_of_sibling`, `descendant_of_stepsibling`, `parent` (father/mother), `ancestor` (grandparent...), `stepparent`, `aunt_uncle`, `in_law` (son/daughter/father/mother/brother/sister-in-law), `other` (cousin, friend, any other household member). Common synonyms (`son`, `niece`, `grandmother`, ...) are accepted. Default `other`. The spouse needs none. |
| `relationship_to_spouse` | only for joint returns, to count the person as the spouse's dependent. Default: same as `relationship` for child/descendant/other, else `other` |
| `birth_date`, `death_date` | or `age_at_year_end` instead of a birth date. A missing age is assumed to satisfy §152(c)(3) (noted in the trace) |
| `gross_income` (alias `income`) | their income in the calendar year (§152(d)(1)(B), §151(b)); default 0 |
| `abode` | lives in the taxpayer's household: `true` = the whole taxable year, `false`, or a list of `[start,end]` periods (more than half the year = more than half the days of the year) |
| `abode_with_spouse` | same, but measured against the household of the taxpayer's **spouse** (used only when the spouse's dependents are tested on a joint return, and to decide whether the person is a qualifying child of the spouse, i.e. of "another taxpayer" for §152(d)(1)(D)). Default: same as `abode`. Use it when a child lives with one spouse but not the other (`"abode": false, "abode_with_spouse": true`). |
| `maintained_household_abode` | for a parent living in a separate household maintained by the taxpayer (§2(b)(1)(B)); default = `abode` |
| `married` | married at close of the year (relevant to §2(b)(1)(A)(i)) |
| `joint_return_filed` / `joint_return_only_for_refund` | the person made a joint return with their spouse (only for refund: still bars §152(b)(2) but not §152(c)(1)(E)) |
| `qualifying_child_of_other_taxpayer` | bool, §152(d)(1)(D): the person is a qualifying child of some taxpayer who is not in the case (e.g. a niece living with her own parents). A qualifying child of the taxpayer's *spouse* is derived automatically from the spouse's data (`abode_with_spouse`, age, ...) and needs no flag. |
| `blind`, `nonresident_alien`, `dependent_of_another`, `itemizes` | used when the person is the taxpayer's spouse |

## `marriages`

`{"spouse": "Bob", "date": "1992-02-03", "divorce_date": null, "legal_separation_date": null}`
(`spouses: ["Alice","Bob"]` also accepted; if the case does not name the spouse, omit `spouse` and a placeholder person `"Spouse"` is created — it can then be described in `people` under that name, e.g. to give the joint-return spouse's income). A marriage ends by divorce/annulment
(`divorce_date`) or by the spouse's `death_date` (given in `people`). `legal_separation_date` =
decree of divorce or separate maintenance (§7703(a)(2)). List every marriage of the taxpayer,
including remarriages (§2(a)(2)(A)). Marital status is decided from these dates.

## `employer` (§3301 / §3306)

```
"employer": {
  "type": "private",          // private | us_government | state | political_subdivision |
                              // foreign_government | international_organization | school |
                              // hospital | nurses_training_school
  "american": false,          // "American employer" (needed only for work outside the U.S.)
  "employees": [ <group>, ... ],
  "employment_days": [ {"date": "2015-03-02", "individuals": 1, "service_type": "general"},
                       {"year": 2015, "count": 12, "individuals": 1} ]  // 12 days in different weeks
}
```
`employment_days` supports the 10-days tests of §3306(a)(1)(B), (a)(2)(B), (c)(1)(A)(ii) (calendar
weeks are ISO weeks); entries may carry `service_type` (`general` default, `agricultural`),
`in_employment` (default true), `h2a_alien`.

A **group** is `count` identical employees (default 1) — all their payments are per employee:

| key | meaning |
|---|---|
| `name`, `count` | |
| `service_type` | `general` (default), `agricultural`, `domestic` (private home / college club / chapter) |
| `payments` | list of `{"year": 2015, "date": "2015-06-01", "service_date": ..., "amount": 5207, "medium": "cash"\|"other", "kind": ..., ...}` (amount = cash value). Shortcut: group-level `year` + `amount` |
| `location` | `us` (default), `outside_us`, `contiguous_country_with_agreement` |
| `us_citizen` (default false), `is_employee` (default true; `false` = independent contractor, no employment, §3306(c)), `h2a_alien` | |
| `relationship_to_employer` | `spouse`, `parent` (employee is the employer's parent), `child` (employee is the employer's child), `other`; with `under_21` (bool/periods) or `birth_date` for children |
| `student_of_employer`, `spouse_of_student_of_employer`, `patient_of_employer`, `student_nurse`, `committed_to_penal_institution` | bool or period list (checked on the payment's `date`/`service_date`; with only a `year`, the period must cover the whole year) |
| `death_date` | of the employee, for §3306(b)(15) |

Payment `kind`: `remuneration` (default), `sickness_or_accident_plan` (b)(2)(A), `death_plan` (b)(2)(C),
`termination_plan` (b)(10) with `termination_reason` (`death` / `disability_retirement`), `under_employer_plan`
(default true; the (b)(2) and (b)(10) exclusions apply only if the payment is made under an employer plan, so set it `false` when the case shows a one-off payment outside any plan), `would_have_been_paid_anyway` (default false), `survivor_payment` (b)(15).
`in_course_of_trade_or_business` (default true) matters for non-cash payments, (b)(7).
Payments of the preceding year are needed for the employer tests (give them with their `year`).
A payment is wages of the calendar year in which it is **paid** (`date`, or `year` if only the year is known); `service_date` (when the work was done) is only used for the period flags above and the under-21 test, never to choose the year. Payments of other kinds (retirement-fund contributions, health-insurance premiums, retirement pay for age) are ordinary `remuneration`: §3306(b) excludes only sickness/accident-disability plans (b)(2)(A), death plans (b)(2)(C), (b)(7), (b)(10), (b)(11), (b)(15) — if a payment is not remuneration for employment at all (e.g. made to a retired person for no service), leave it out. The place where the work was done is `location` (`us` default). A fact with no entry in the model (e.g. adoption, heart attack, hospital stay of the taxpayer) is represented by its statutory effect: an adopted child is `child`; a death is `death_date`; a taxpayer's own patient/student status matters only in the employer's group data.
The $7,000 cap applies per employee per year, in date order.

## Example (train case 3)

```json
{
  "taxable_year": 2017,
  "taxpayer": {"name": "Alice", "gross_income": 95129},
  "people": [
    {"name": "Bob", "death_date": "2015-03-15"},
    {"name": "Charlie", "relationship": "son", "birth_date": "2000-07-05", "abode": true}
  ],
  "marriages": [{"spouse": "Bob", "date": "1994-11-23"}]
}
```
→ `= 19039`. More in `examples/` (`run_examples.sh` checks all four against `../train.json`).

## Interpretation choices (where the statutes are silent or ambiguous)

* On a joint return §1(a) imposes one tax on the joint taxable income; the statutes give no way to split it, so the `= N` line is the **whole joint tax** whichever spouse is the taxpayer asked about (put the combined gross income on the taxpayer if only a combined figure is known). The §3301 excise tax is the employer's own and is added to it.
* Where the taxpayer may either itemize or take the standard deduction, the model does not choose: `itemizes` (default `false`) states the election.
* Facts about household maintenance, ages and income that the case leaves open take the documented defaults (income 0, age requirements met, household cost over half); the ones that matter are flagged `ASSUMED` in the trace.

* Negative taxable income gives zero tax. Gross income is never inferred from wages.
* §7703(b) is applied (the statutes refer to "section 7703" as a whole).
* On a joint return each spouse gets a personal exemption and own aged/blind amounts; on a separate
  return the spouse's only if §151(b) allows it.
* "For the taxable year" abode tests (§2(a)(1)(B), §2(b)(1)(B), §152(d)(2)(H)) require the whole of the
  period the person was alive in that year; "more than one-half" tests count days of the full year.
* §3306(a)(2)(A)/(3) wage tests ignore the §3306(c)(1)(A)/(2) test to avoid circularity; the
  non-domestic wages are taxed if the person is an employer under (a)(1) or (a)(2), domestic wages only under (a)(3).
* Under §3306(c)(B) work outside the U.S. needs `us_citizen: true` and `american: true`.
