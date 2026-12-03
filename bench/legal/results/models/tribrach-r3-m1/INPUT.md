# Writing a case (input format)

A case is one JSON file. Run it with

```
./why case.json                      # decisions with why trees, then the amount with a trace
./why case.json facts                # the facts the case became (including the stage complements)
./why case.json whynot head_of_household Alice     # why a decision does not follow
```

The answer is the last line (`= 62000`): the tax in whole dollars, income tax (§1) **plus** the
unemployment excise tax (§3301) the taxpayer owes as an employer, for the taxable year of the case.

Only the statutes in `statute.md` are applied. Everything the statutes treat as a fact (dates, who is
related to whom, who lives where, who pays whom) goes into the case; everything they decide (married,
surviving spouse, head of household, dependent, exemption, standard or itemized deduction, employer,
employment, wages, rates) is decided by the model. **Do not put a conclusion in the case** (for example,
do not state that someone is a dependent or a surviving spouse): give the facts and let the rules decide.
Unknown field names are rejected with an error, so a typo cannot silently change the answer.

## Conventions

- **Taxable year**: the calendar year `year`. The statutes' "calendar year" and "taxable year" are the same.
- **Dates**: `"YYYY-MM-DD"`. A bare year (`"1999"` or `1999`) is accepted: it means 1 January for starts
  (`born`, marriage `date`, `from`) and 31 December for ends (`died`, `ended`, `legally_separated`, `to`).
  Give full dates whenever the order inside a year matters (who is younger, who died first).
- **Money**: plain numbers in dollars (`5207`, `1200.50`). No `$` or commas.
- **Booleans**: `true` / `false`. Every boolean defaults to `false` unless the table says otherwise.
- **Names**: every person is a string, unique in the case. The taxpayer must be in `people`.
- `note`, `description`, `question`, `expected_tax` may be added anywhere they are listed, for the writer's
  own use; the model ignores them.

## Top level

| field | meaning | default |
|---|---|---|
| `taxpayer` | name of the person whose tax is asked | required |
| `year` | the taxable year | required |
| `people` | list of persons (below), including the taxpayer | required |
| `marriages` | list of marriages (below) | none |
| `relations` | list of family relations (below) | none |
| `joint_return` | the taxpayer and the spouse make a single return jointly | false |
| `deduction` | `"standard"` or `"itemized"` (the taxpayer's election under §63(b)) | `"standard"` |
| `itemized_deductions` | itemized deductions otherwise allowable (§63(d)), before the §68 reduction | 0 |
| `deductions_for_agi` | deductions allowable in arriving at adjusted gross income (§63(d)(1)) | 0 |
| `maintains_household` | the taxpayer furnishes over half of the cost of maintaining the household that is his or her home (§2(a)(1), §2(b)(1), §7703(b)(2)) | false |
| `spouse_itemizes` | the spouse itemizes deductions on a separate return (§63(c)(6)(A)) | false |
| `spouse_absent_last_6_months` | during the last 6 months of the year the spouse is not a member of the household (§7703(b)(3)) | false |
| `payments` | remuneration the taxpayer paid as an employer (below) | none |
| `employed_days` | days on which the taxpayer employed individuals (below) | none |

If the taxpayer has no marriage that matters and paid nobody, only `taxpayer`, `year` and `people` are needed.
A married taxpayer who does not say `"joint_return": true` is treated as not making a joint return.

## `people`

One entry per person the case mentions who matters to a rule: the taxpayer, spouses (also dead or former
ones), children and other relatives, employees who are related to the taxpayer.

| field | meaning | default |
|---|---|---|
| `name` | required | |
| `born` | birth date. Optional: give it (or `age`) when the case does; it matters for the taxpayer's own age tests (65) and for the age tests of §152(c)(3) (younger than the taxpayer or other person, under 25) and §3306(c)(5)(B) (under 21). If the case gives neither `born` nor `age` for a relative, leave both out: the model then takes the §152(c)(3) age requirements as met (reading 6) and says so in the why tree | unknown |
| `age` | age at the close of the taxable year, instead of `born` | unknown |
| `died` | date of death | alive |
| `gross_income` | gross income for the calendar year | 0 |
| `income` | income for the calendar year (§152(d)(1)(B): a qualifying relative must have none) | = `gross_income` |
| `earned_income` | earned income (§63(c)(5)(B)) | = `gross_income` |
| `blind` | blind at the close of the year (for a spouse who died during the year: blind at the time of death) | false |
| `nonresident_alien` | `true` = nonresident alien at some time in `year`; or a list of years, e.g. `[2015, 2016]` (needed for the spouse's death year, §2(a)(2)(B)) | false |
| `abode` | how long this person had the same principal place of abode as the taxpayer, in the household the taxpayer maintains (below) | none |
| `abode_with` | how long this person had the same principal place of abode as **another person of the case** (not the taxpayer): an object, name → the same forms as `abode`, e.g. `{"Bob": "all_year"}`. Only "more than one-half" is used, for §152(c)(1)(B) applied to that other person: with the relations of the case, the model then decides whether this person is a qualifying child of that other person, and so not a qualifying relative of the taxpayer (§152(d)(1)(D)), or, if the person is the taxpayer, a dependent of another taxpayer (§152(b)(1), §151(d)(2), §63(c)(5)) | none |
| `separate_household` | the taxpayer maintains a separate household that is this person's (a parent's) principal abode for the whole year (§2(b)(1)(B)) | false |
| `joint_return` | this person made a joint return with his or her spouse for the year (§152(b)(2)) | false |
| `joint_return_only_for_refund` | that joint return was only to claim a refund (§152(c)(1)(E)) | false |
| `dependent_of_another` | this person is a dependent of another taxpayer who is **not** a person of the case (a qualifying child of another person of the case is decided by the model from `abode_with`; use this flag for a qualifying relative of someone else, or for someone outside the case). For the taxpayer: §152(b)(1) (no dependents), §151(d)(2), §63(c)(5). For the spouse: §151(b) | false |
| `exemption_allowable_to_another` | a §151 deduction is allowable to another taxpayer for this person (implied by `dependent_of_another`) | false |
| `qualifying_child_of_other` | this person is a qualifying child of a taxpayer other than the taxpayer (§152(d)(1)(D)), where that other taxpayer is **not** a person of the case. If the other taxpayer is in `people`, use `relations` and `abode_with` instead and let the model decide (this flag is a conclusion) | false |
| `committed` | periods the person was committed to a penal institution: `[{"from": "2015-01-24", "to": "2019-05-05"}]` (§3306(c)(21)) | none |
| `relation` | shorthand: this person's relation **to the taxpayer** (one word from the list below) | none |

`abode` takes one of:
- `"all_year"` or `"none"`;
- a number of months (`7`); more than 6 is "more than one-half"; 12 is the whole year;
- a list of periods: `[{"from": "2019-03-01", "to": "2019-12-31"}]` (days are counted, inclusive).

"More than one-half of the year" (§152(c)(1)(B), §2(b)(1)(A), §7703(b)(1)) needs more than half. "For the
taxable year" without a fraction (§2(a)(1)(B) surviving spouse, §2(b)(1)(B) parent, §152(d)(2)(H) member of
the household) needs the whole year.

## `marriages`

```json
{"between": ["Alice", "Bob"], "date": "1992-02-03", "ended": "2010-06-01", "legally_separated": "2009-01-15"}
```

- `between`: the two names. Both must be in `people`. A death goes in the person's `died`, not here.
- `date`: wedding date (default: long before any year of the case).
- `ended`: date the marriage ended other than by death (divorce, annulment).
- `legally_separated`: date of a decree of divorce or of separate maintenance that leaves the spouses
  legally separated but still spouses (§7703(a)(2)).

If the story only says the taxpayer remarried, add a spouse under any name and a marriage with its date.
Marriage is judged as §7703(a)(1) says: at the close of the year, or at the moment of death if the spouse
died in the year.

## `relations`

```json
{"person": "Charlie", "is": "son", "of": "Alice"}      // Charlie is Alice's son
{"person": "Charlie", "is": "son", "of": ["Alice", "Bob"]}
```

`person` is **the relative**, `of` is the person he or she is a relative of. `of` may be any person of the case, not only the taxpayer (needed for a qualifying child of someone else). An adopted child is a `son`/`daughter`. Words (case does not matter;
`-`, `_` and space are the same):

| word(s) | meaning |
|---|---|
| `son`, `daughter`, `child` | child of `of` |
| `father`, `mother`, `parent` | parent of `of` |
| `stepson`, `stepdaughter`, `stepchild` | stepson/stepdaughter of `of` |
| `stepfather`, `stepmother`, `stepparent` | stepfather/stepmother of `of` |
| `brother`, `sister`, `sibling` | brother or sister of `of` |
| `stepbrother`, `stepsister`, `stepsibling` | stepbrother or stepsister |
| `nephew`, `niece` | son or daughter of a brother or sister of `of` |
| `aunt`, `uncle` | brother or sister of a parent of `of` |
| `son-in-law`, `daughter-in-law`, `father-in-law`, `mother-in-law`, `brother-in-law`, `sister-in-law` | the in-law |
| `grandchild`, `grandson`, `granddaughter`, `great-grandchild`, … , `descendant` | descendant of `of` |
| `grandparent`, `grandfather`, `grandmother`, … , `ancestor` | ancestor of `of` |

The model derives the rest: a child of a child is a descendant; two people with a common parent in the case
are brothers or sisters; a child of a sibling is a nephew or niece; a sibling of a parent is an aunt or uncle.
A stepchild is **not** derived from a marriage: say `stepson` / `stepdaughter` explicitly. Relatives the
statutes do not mention (cousin, grandnephew …) are not needed, and spouses go in `marriages`.

## `payments` (§3301, §3306)

Each entry is remuneration the taxpayer, as a possible employer, paid. Payments in other years than `year`,
`year - 1` and `year - 2` are ignored; only wages paid in `year` are taxed, but those of `year - 1` decide
"employer" (§3306(a): "during the calendar year or the preceding calendar year").

```json
{"count": 87, "amount": 5207, "year": 2015}                        // 87 different employees, $5207 each
{"to": "Dora", "amount": 1200, "service": "domestic"}               // one named employee
```

| field | meaning | default |
|---|---|---|
| `amount` | remuneration **per employee** (cash value if not paid in cash) | required |
| `count` | number of different employees paid exactly `amount` each (not with `to`) | 1 |
| `to` | the employee's name. Entries with the same `to` and `year` are one employee for the $7,000 limit (§3306(b)(1)); applied in list order. Use a name from `people` for family rules | none |
| `year` | calendar year paid (or give `date`) | the taxable year |
| `date` | date of payment/service; used for "under 21" (§3306(c)(5)(B)) | 31 Dec of `year` |
| `cash` | paid in cash | true |
| `service` | `"general"`, `"agricultural"` (agricultural labor) or `"domestic"` (domestic service in a private home, local college club, or local chapter of a college fraternity or sorority) | general |
| `kind` | `"remuneration"`, `"disability_plan"` (§3306(b)(2)(A)), `"death_plan"` ((2)(C)), `"termination_death"`, `"termination_disability"` (both (b)(10)), `"survivor_payment"` | remuneration |
| `under_plan` | the plan/system of the employer exists (for the plan kinds) | true |
| `would_have_been_paid_anyway` | for `termination_*`: would have been paid had the employment not ended | false |
| `in_course_of_trade_or_business` | the service was in the course of the employer's trade or business | true |
| `survivor_of_employee_died` | date the employee died, for a payment to a survivor or estate (excluded if paid after the calendar year of death, §3306(b)(15)). `to` names the **employee** who died (the payee's identity does not matter) | none |
| `performed` | `"us"` or `"abroad"` | us |
| `us_citizen`, `american_employer` | for `abroad`: employee is a US citizen, employer is American (§3306(c)(B)) | false |
| `in_contiguous_country_with_agreement` | for `abroad`: in a contiguous country with an unemployment-compensation agreement | false |
| `alien_h_agricultural` | agricultural labor by an alien admitted under INA §§214(c) and 101(a)(15)(H) | false |
| `employer_is` | who employs: `"private"`, `"us_government"`, `"state_or_subdivision"`, `"foreign_government"`, `"international_organization"`, `"school"`, `"hospital"`, `"nurses_training_school"` | private |
| `employee_is` | `"ordinary"`, `"enrolled_student"` (enrolled and regularly attending classes at the employing school), `"spouse_of_enrolled_student"`, `"patient"` (of the employing hospital), `"student_nurse"` (enrolled and attending a nurses' training school), `"committed_to_penal_institution"` | ordinary; penal is inferred from the person's `committed` periods and `service_from`/`service_to` (or `date`/`year`) |
| `service_from`, `service_to` | period of the service, to match against `committed` | the year |

Family rules (§3306(c)(5)) come from `people`/`relations`/`marriages`: a payment `to` the taxpayer's parent
(the taxpayer is the parent's son or daughter), to the taxpayer's spouse (married at some time in that
year), or to the taxpayer's child who is under 21, is not employment.

## `employed_days` (§3306(a)(1)(B), (a)(2)(B), (c)(1)(A)(ii))

Needed only when the 10-days test could matter. Entries are either single days or a summary:

```json
{"date": "2015-03-02", "individuals": 1, "service": "general"}
{"year": 2014, "service": "agricultural", "individuals": 5, "days_in_different_weeks": 10}
```

`individuals` = how many individuals were employed that day (default 1; agricultural days need 5 or more);
`service` as above. A calendar week is Sunday to Saturday. Two dated days in the same week count once.
In the summary form, `days_in_different_weeks` days are taken to lie in different weeks. The test needs
10 such days in the year or in the preceding year.

## Turning case text into facts (conventions)

- **Maintaining a household** (§2(a)(1), §2(b)(1), §7703(b)(2)): `maintains_household` is `true` when the case says the
  taxpayer maintains, keeps up or pays for the home ("the house that Alice maintains", "Alice's place" as her
  home), or gives her more than half of the cost. It stays `false` when the case only says people live together,
  or gives the taxpayer half or less of the cost (a 60/40 split in her favour is "more than half"; 40% is not).
- **Pay the taxpayer receives** (as an employee, a patient, a prisoner, ...) is not a `payments` entry: `payments` are
  only what the taxpayer pays as an employer. What the taxpayer receives is part of `gross_income` (and `earned_income`).
  The statutes in `statute.md` have no exclusion for it, nor for foreign or non-resident income.
- **Several itemized deductions**: add them and enter the total in `itemized_deductions`.
- **Unnamed persons** (the spouse, a husband): give them a placeholder name. **Unknown income** of a relative is 0
  (the default) unless the case says otherwise; **unknown ages** are left out (reading 6).
- **A relationship "since" a date, an adoption**: only the relationship matters, not when it began; time spent in the
  household goes in `abode`.

## What the model does not take

No credits, no alternative tax, no other chapters, no sections that are not in the statutes (an estate,
trust or partnership is not an individual taxpayer here, so §63(c)(6)(D) is not used).

## How the statutes were read (where the text leaves a choice)

1. **Taxable income** is never negative (0 at least). The tax (income tax + §3301 tax) is rounded once, at the
   end, to the nearest dollar (half up).
2. **Joint return**: gross income of the taxpayer and the spouse are added. On a joint return each spouse is a
   taxpayer: §151(a) allows the exemptions to "an individual", §151(b) first clause gives "the taxpayer" an
   exemption, and §63(f)(1)(A), (2)(A) give "the taxpayer" the aged and blind amounts "for himself". So both
   spouses get their own exemption (subject to §151(d)(2) and the phase-out on the combined AGI) and their own
   aged and blind amounts. The *additional* exemption "for the spouse" in §151(b), and the spouse amounts of
   §63(f)(1)(B)/(2)(B) that depend on it, exist for the case where "a joint return is not made" (the spouse is
   then not a taxpayer on the taxpayer's return); they are used only on a separate return (the spouse has no
   gross income and is not another's dependent). Reading them to take the spouse's exemption away on a joint
   return would make a joint return worse than two separate ones, which the structure of §151(b) excludes. On a
   joint return, the dependents of the spouse count too (§151(c): "the taxpayer" is both spouses): an exemption
   is allowed for each qualifying child of the spouse that the case shows (`relations` and `abode_with`).
   The tax asked for is the tax on the joint return; the model does not split it between the spouses. A joint
   return cannot be made if either spouse is a nonresident alien at any time in the year (§2(a)(2)(B)); then the
   taxpayer is a married individual not making a joint return.
3. **§7703(b)** is read as part of "section 7703", which §1, §63(g), §68(b) (and §2(b)) use for marital status.
   Marital status is therefore: §7703(a), then §7703(b) if its three conditions hold.
4. **Head of household v. §1(d)**: a taxpayer whose spouse was a nonresident alien is "not married" under
   §2(b)(2)(B) and, if the household rules are met, is a head of household; §1(b) then applies, not §1(d).
   Likewise §2(b)(2)(C): a taxpayer whose spouse died during the year is married at the close of the year.
5. **Surviving spouse**: the dependent child must live in the taxpayer's home for the whole year
   (`abode: "all_year"`, or 12). Remarriage means any marriage that starts after the death and by the close
   of the year. "A joint return could have been made" means neither spouse was a nonresident alien at any
   time in the year of the death.
6. **Qualifying child age**: younger than the taxpayer (judged by birth dates, else by ages; if neither
   comparison is possible the relative is taken to be younger) and under 25 at the close of the year (someone
   born on or before 31 December of `year - 25` is too old). A person with neither `born` nor `age` is taken to
   meet both requirements (the case gives no ground to say otherwise); for §3306(c)(5)(B) such a person is not
   taken to be under 21. **Age 65**: the 65th birthday falls on or
   before 31 December of `year` (or on or before the date of death, if the person died in the year).
7. **Qualifying relative**: must have no income and must not be a qualifying child of the taxpayer (decided by
   the rules) or of any other taxpayer. The model decides the latter for the other persons of the case: a person who is a
   child, brother, sister, ... (§152(c)(2)) of another person Z of the case, shares Z's principal abode for more
   than half of the year (`abode_with`), is younger than Z and under 25 and has not filed a joint return is Z's
   qualifying child; the flag `qualifying_child_of_other` is for a Z outside the case. That another taxpayer
   claims the person does not by itself matter. A taxpayer who is a dependent of another (a qualifying child of
   another person of the case, or the flag) has no dependents (§152(b)(1)), no exemption amount (§151(d)(2))
   and the §63(c)(5) limit. Not decided: whether a person is the dependent of Z as a *qualifying relative*
   (use `dependent_of_another`), and whether Z is himself a dependent (§152(b)(1) as to Z).
8. **Employer and wages**: general service (§3306(a)(1)), agricultural labor ((a)(2)) and domestic service
   ((a)(3), (4)) are separate regimes: the $1,500 test counts general-service wages only, the $20,000 test
   agricultural wages only, the $1,000 test cash wages for domestic service only; a person who is an employer
   for one regime is taxed only on that regime's wages (§3306(a)(4)). Wages are capped at $7,000 per employee
   and calendar year over all that employee's wages, in the order of `payments`.
9. **Stepchildren**: §152(c)(2) and (d)(2) have no rule for stepchildren (only stepbrothers, stepsisters, stepfathers
   and stepmothers), so a stepson is a qualifying relative only as a member of the household for the whole year
   (§152(d)(2)(H)); he is a "stepson" for §2(a)(1)(B)(i) if he is a dependent. No other rule on stepchildren
   (for example a §152(f)) is in `statute.md`.
10. **Years 2018-2025**: §63(c)(7) amounts ($12,000 / $18,000; joint and surviving spouse 200% of $12,000),
   exemption amount zero (§151(d)(5)), no §68 reduction (§68(f)). The §151(d)(3) phase-out and §68 amounts are
   used for other years, with the applicable amount of §68(b) for the taxpayer's status.

## Example

The second training case: *Alice and Bob married Feb 3rd 1998 and have a son Charlie, born April 1st 1999.
Bob died on Jan 1st 2017. In 2019 Charlie lives at the house that Alice maintains as her principal place of
abode. Alice's gross income for 2019 is $236422. Alice takes the standard deduction.*

```json
{
  "taxpayer": "Alice",
  "year": 2019,
  "people": [
    {"name": "Alice", "gross_income": 236422},
    {"name": "Bob", "died": "2017-01-01"},
    {"name": "Charlie", "born": "1999-04-01", "abode": "all_year"}
  ],
  "marriages": [{"between": ["Alice", "Bob"], "date": "1998-02-03"}],
  "relations": [{"person": "Charlie", "is": "son", "of": ["Alice", "Bob"]}],
  "maintains_household": true,
  "deduction": "standard"
}
```

`./why examples/ex2.json` decides, among others, `surviving_spouse Alice`, `qualifying_child Charlie Alice`,
`dependent Charlie Alice`, `rate_schedule Alice 1(a)`, and then:

```
  §63(c)(2)(A): 200% of $12,000 (§63(c)(7), years 2018-2025) = basic standard deduction $24,000
  §63: taxable income = max 0 ($236,422 − $24,000 − $0) = $212,422
  §1(a): tax on taxable income $212,422 (over $140,000) = $35,928.50 + 36% × ($212,422 − $140,000) = $62,000.42
  Total: income tax $62,000.42 + §3301 tax $0 = $62,000.42, rounded to the nearest dollar = $62,000
= 62000
```

The other three training cases are `examples/ex1.json` (joint return, 87 employees: §3301 tax),
`examples/ex3.json` (surviving spouse in 2017, exemptions and the 2017 standard deduction) and
`examples/ex4.json` (service by a person committed to a penal institution). `tests/` holds further
cases with hand-computed answers (head of household, §7703(b), aged and blind, §68, phase-out,
domestic and agricultural employers, the $7,000 limit, …); `./check-tests.sh` runs all of them.
