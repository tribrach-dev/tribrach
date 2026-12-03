# Changes after reading the 53 notes (`../notes.json`)

Notes are cited as `tax_case_N`. 53 notes cover the 96 cases; the rest of the cases left none.
`./check.sh`: the 4 training cases still give 27181, 62000, 19039, 0 and all 35 earlier regression cases
still pass; 4 new regression cases were added (`tests/`). No existing reading of the statute was changed.

## Grouping

Of the 53 notes, about half say "nothing material" or name only an assumption for a fact the story left unstated.
The others fall into the groups below. For each group: is the model wrong, incomplete, or right?

| # | group | notes | verdict |
|---|---|---|---|
| 1 | Dated family relations ("father since 1978-04-15") | 27, 18, 11 | **incomplete** → change 1 |
| 2 | Shared cost of a home (40/60, 25/75) | 2, 73, 75, 9, 21 | **incomplete** → change 2 |
| 3 | Tax of a joint return cannot be split | 2, 79, 21, 71, 73 | model right → documented |
| 4 | Facts about other employers / the taxpayer's status as patient, student, State employee | 45, 89, 19, 74, 13, 4 | model right (could already be entered) → documented |
| 5 | A payment to a person in the case does not give him income | 58, 14, 72, 86, 94, 29 | model right → documented |
| 6 | Retirement-fund and health-insurance payments, "no exclusion in the text" | 32, 26, 52, 47, 20, 29, 94 | model right → documented |
| 7 | No support test for dependents | 18, 20, 61, 80, 53, 75, 51, 94, 4 | model right → documented |
| 8 | Unknown ages / unstated marital status / unnamed spouse / unstated maintainer | 98, 99, 22, 60, 64, 85, 31, 87, 77, 25, 91, 46, 35, 39, 61 | model right → documented |
| 9 | Taxpayer's own death in the year | 23, 2 | model right → documented |
| 10 | "Different calendar weeks" must be worked out by the user | 91 | model right → documented |

(The numbers in the notes column are the case numbers of `tax_case_N`.)

## Changes to the model (`Law.lean`)

### 1. `since` on a relation (group 1; §152(c)(2), (d)(2), §2(a)(1)(B), §3306(c)(5))
Notes `tax_case_27`, `_18`, `_11`: the story dates a relation ("Bob is Alice's father since April 15th, 1978";
"Bob is Charlie's brother since October 12, 1992") and the input format had no place for the date. Two sessions
(`_18`, `_11`) read it as a *birth date* and entered one, which can change who is a qualifying child
(`_11` said so itself: with the birth date Bob left Alice's dependents, without it Bob was a qualifying relative).
The statutes describe a relationship (§152(c)(2), (d)(2)); they give it no date and derive no age from it. So the
model now accepts `"since"` on a relation, uses it for one thing, and says so in `INPUT.md`: a relationship that
begins after the end of the taxable year does not exist in that year; any earlier `since` changes nothing.
It never becomes a birth date. (`parseRel`, `Case.childPairs`, `baseFacts`; the kind is still validated.)
Tests: `relation_since_past`, `relation_since_future`.

### 2. `cost_shares` on a household (group 2; §2(a)(1), §2(b)(1), §7703(b)(2))
Notes `tax_case_2`, `_73`, `_9`, `_75`, `_21`: the story gives a split ("Bob pays 40% of the cost"). The statutes
ask only whether a person furnishes **over half** of the cost, which the model had as the single field
`maintained_by`; sessions had to work out the majority holder by hand, and one (`_2`) concluded the split "cannot be
represented" and dropped it. A household may now carry `cost_shares` (names to numbers in one unit). Whoever has
more than half of the total is the maintainer; an exact half, or no majority, means nobody maintains it
(the "furnished by such individual" test of §2(a)(1) and §2(b)(1) fails). If `maintained_by` is also given and
disagrees, the case is an error rather than a silent choice. Tests: `cost_shares_majority`, `cost_shares_even`.

## Not changed, with reasons (documentation added to `INPUT.md`)

* **Group 3, joint return** (`_2`, `_79`, `_21`, `_71`, `_73`). §1(a)(1) imposes one tax on the couple's
  combined taxable income; nothing in the statutes divides it. Reporting all of it for the named spouse is the
  only statutory answer. Reading 9 in `INPUT.md`.
* **Group 4, other employers and status** (`_45`, `_89`, `_19`, `_74`, `_13`, `_4`). The sessions said the
  model "has no way to enter" Alice's stay as a hospital patient, her enrolment, or the State as employer. It can:
  a payment with another `employer`, `employer_type` and `employee_status` is accepted (checked with a hospital
  case). But §3306(c)(7), (10) concern whether the *payer's* §3301 tax applies, and §3301 taxes the employer, so
  they cannot change an employee's tax; the statutes give the employee no income exclusion. The notes' answers
  are therefore right. Documented under `payments`.
* **Group 5, payments are not income** (`_58`, `_14`, `_72` gave the employee Bob gross income by hand; `_86`, `_94`,
  `_29` did not). I did not make the model derive income from a payment: sessions enter employer-paid insurance as a
  payment to a dependent parent (`_20`, `_29`, `_94`), which is support, not income, and a derived income would
  wrongly remove that dependent. The tests of §152(d)(1)(B) and §151(b) look at what the case says about the person.
  Documented under `payments`.
* **Group 6, benefits** (`_32`, `_26`, `_52`, `_47`, `_20`, `_29`, `_94`). `statute.md` has only (b)(1), (2)(A), (2)(C),
  (7), (10), (11), (15). Remuneration "including benefits" is wages, so retirement-fund and health-insurance payments
  are wages, as every session that met them concluded. `_32`: a retirement bonus is not (b)(10), which needs a
  termination because of death or disability retirement.
* **Group 7, support test**: §152(c)(1)(D) and (d)(1)(C) are not in `statute.md` (the lettering skips them), so the
  model asks no support question. Reading 10.
* **Group 8**: defaults ("nothing assumed that the story does not say") are the model's stated rule and all
  sessions applied them consistently; where the answer turned on one, the note says so and it follows
  from the missing fact, not from a model error. Reading 11.
* **Group 9, taxpayer dies in the year** (`_23`): `statute.md` has no short-year rule, so no proration; §7703(a)(1)
  and §2(b)(2)(C) concern the *spouse's* death. Reading 8 now says this instead of "not modelled".
* **Group 10, calendar weeks** (`_91`): the statute names "a different calendar week" but not what a week is;
  inventing one would be a new reading. The user groups days. Reading 12.
* `tax_case_71` (year given as 356472) and `tax_case_82` (the session says something "could not be represented" without saying what) are case-specific
  oddities, not model gaps.

## Seen, left alone (no note gives a reason to doubt it)
* §151(b) says the spouse has "no gross income", but the model also treats `other_income` as income there (INPUT
  describes it so). It would matter only for a separate-return spouse who has tax-exempt income and no gross income.
* Reading 6 lets a person who paid only agricultural wages be an employer under §3306(a)(1) (e.g. one worker paid
  $9,000 → wages $7,000 ≥ $1,500) although §3306(a)(2) has a $20,000 test for agricultural labor. `tax_case_51`
  ($23,200 to one farm worker, tax $420) depends on it; the note does not question it.
