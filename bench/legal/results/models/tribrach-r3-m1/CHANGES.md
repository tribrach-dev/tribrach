# Changes to the model

Source: the 50 notes in `../notes.json` (cited by case name, e.g. `tax_case_96`). Every decision below is made from
`../statute.md` alone. After the changes: the 4 training cases still give 27181, 62000, 19039, 0
(`./check-examples.sh`), and all of `./check-tests.sh` passes (two old expectations changed, see 1; four new tests).

## Changes

### 1. Joint return: each spouse is a taxpayer (reading 2 in INPUT.md, §151(a), (b), (c), §63(f)) — behaviour change

Notes: `tax_case_3`, `_96`, `_57`, `_62`, `_63`, `_65`, `_36`, `_73`, `_58`. Several say outright that the
model's reading is a judgment call and that a second exemption would lower the tax (`_96`: 8,171 vs 7,611;
`_57`: 4,373 vs 4,073; `_62`: 1,844). None of them rests on a rule outside the statute.

The old reading: §151(b) gives the spouse an exemption only "if a joint return is not made", §63(f)(1)(B)/(2)(B) need
that exemption, so on a joint return only the taxpayer's own exemption and amounts count. The statute does not support
that:
- §151(a) allows the exemptions "in the case of an individual"; §1(a)(1) taxes each married individual who makes the
  joint return; §151(b) first clause gives "the taxpayer" an exemption and §63(f)(1)(A), (2)(A) give "the taxpayer" the
  aged and blind amounts "for himself". On a joint return both spouses are such taxpayers.
- The words "if a joint return is not made" in the *additional* spouse exemption only make sense as a rule for the
  separate return, where the spouse is not a taxpayer on the taxpayer's return. Read the old way, joint filers would
  lose the spouse's exemption that two separate returns give them (§1(d) filers get both), which the clause cannot mean.

Now (rules in stage 5 and 6, trace line in `amount`):
- `exemption_for S joint_spouse`: on a joint return the spouse has his own exemption (zero if a §151 deduction is
  allowable to another taxpayer for him, §151(d)(2); phase-out on the combined AGI as before).
- `additional_amount T joint_spouse_aged` / `joint_spouse_blind`: the spouse's own 65-or-over and blind amounts
  (§63(f)(1)(A), (2)(A)). The (B) rules for the spouse are kept for the separate return.
- §151(c): on a joint return the dependents of either spouse count (the "taxpayer" is both). The model derives
  this for the spouse's qualifying children (see 3).
- The spouse exemption of §151(b) (separate return, no gross income, not another's dependent) is unchanged.

Not changed: the tax is still the tax on the joint return (the notes `_36`, `_73`, `_9`, `_65` only ask whether it
should be split; the statute taxes the couple's combined taxable income and has no split). Stated in INPUT.md.

`tax_case_63` says Alice, who is over 65, got no aged amount. That is not what the model does for the taxpayer: §63(f)(1)(A)
gives it (checked with a joint case, Alice 66, Bob 64: standard deduction $6,000 + $600). The doubt in that note is
about the *spouse's* amount, which is what this change fixes.

Tests: `t04_joint_aged_spouse` 12,395 → 11,499 (Alice aged, Bob aged and blind: three amounts; two exemptions);
`t20_death_year` 4,800 → 4,500 (Bob, who died in 2017, has his own exemption on the joint return). The descriptions were rewritten.

### 2. Age or birth date is no longer required for a relative (§152(c)(3), reading 6; `parseCase`, stage 1) — model was incomplete

Notes: `tax_case_98`, `_99`, `_35`, `_20`, `_87`, `_60`, `_77`, `_85`, `_75`, `_13`, `_49`, `_58`, `_18`, `_11`.
The model rejected any child, brother, sister, descendant or niece without `born`/`age`, so sessions invented placeholder ages
(10, 40, "1997-01-01") or, in `tax_case_58` and `tax_case_49`, dropped the stated relationship, which loses facts the statute
uses. Several sessions tried several ages and got the same tax each time.

The statute makes the age a fact of the case; when the case gives none there is nothing to test. The model already took
a relative to be younger than the taxpayer when no comparison was possible (reading 6). That now also covers "under
25": a person with neither `born` nor `age` is taken to meet §152(c)(3), by a rule that appears in the why tree
("neither a birth date nor an age is given …") so the assumption is visible. For §3306(c)(5)(B) such a person is not
taken to be under 21 (unchanged). A given age still decides as before. Test `t44_age_not_given_hoh`.

### 3. Qualifying child of another person of the case, and dependence on another person (§152(c), (d)(1)(D), (b)(1), §151(d)(2), §63(c)(5)) — model was incomplete

Notes: `tax_case_36` (Charlie lives with Bob, not Alice; the session had to set `qualifying_child_of_other: true`, "a
conclusion, not a raw fact"), `tax_case_59` and `tax_case_70` (same flag set), `tax_case_11` (cannot say whether Alice is
Charlie's dependent).

`abode` was measured only against the taxpayer, so §152(c)(1)(B) could not be applied to anyone else, and §152(d)(1)(D)
("not a qualifying child of … any other taxpayer") and §152(b)(1) depended on the case author stating conclusions.
Added:
- Person field `abode_with` (name → abode), for the same principal abode as another person of the case.
- §152(c)(2) relationship is now computed to any person Z (`qc_relationship_to`), the taxpayer's version is derived from it.
- Rule `qc_of_other_pair P Z`: relationship, abode with Z over half the year, younger than Z and under 25, no joint return;
  Z must not be the taxpayer. From it: `qualifying_child_of_other P` (feeds §152(d)(1)(D)), `dependent_of_another P` (for the
  taxpayer: §152(b)(1) no dependents, §63(c)(5); for the spouse: §151(b)) and `exemption_allowable_to_another P` (§151(d)(2)).
- The stage-2 "unless" conditions on these were rewritten as positive complements (`not_qualifying_child_of_other`,
  `not_dependent_of_another`), because `neg` may not negate a derived predicate. The old flags still work (and now
  also imply the derived consequences), for another taxpayer outside the case.
- On a joint return, a qualifying child of the spouse gets an exemption (see 1). In `tax_case_36` (Alice and Bob file jointly,
  Charlie is Bob's child living with Bob) this means Charlie is Bob's qualifying child and, since the joint return is
  also Bob's, an exempt dependent of the couple.

Left open (stated in INPUT.md): dependence of someone on another person as a *qualifying relative* (use the flag), and whether
Z is himself a dependent. Tests `t45`, `t46`, `t47`.

### 4. Documentation only (INPUT.md), no behaviour change

- **Maintaining a household** (`tax_case_22`, `_35`, `_61`, `_64`, `_39`, `_78`, `_77`, `_9`, `_73`): sessions disagreed on whether "Alice's place" or "the house
  Alice maintains" means that Alice furnishes over half of the cost (two set `true`, three left `false`). §2(b)(1) and §2(a)(1) make
  furnishing over half the condition, so the case text must say it; INPUT.md now gives one rule: "maintains/keeps/pays for the home" or
  more than half of the cost → `true`; only living together, or half or less → `false`.
- **Pay the taxpayer receives** (`tax_case_45`, `_74`, `_4`, `_68`, `_44`, `_82`, `_86`): there is no field for a taxpayer's pay as an
  employee, a patient or a prisoner, and none is needed; the §3306 rules concern the *payer's* wages and tax. It goes into `gross_income`.
- **Survivor payments** (`tax_case_12`): `to` names the employee who died; the payee's identity does not matter.
- **Itemized deductions** (`tax_case_56`, `_97`), **unnamed spouses**, **adopted children** (`tax_case_37`), **"since" dates** (`tax_case_18`): conventions listed.
- **Stepchildren** (new reading 9, see below).

## Notes examined and the model left unchanged

- `tax_case_25`, `tax_case_59`: "the §152(f) stepchild rule". There is no §152(f) in `statute.md`. §152(c)(2) and (d)(2) mention
  stepbrothers, stepsisters, stepfathers and stepmothers, not stepchildren, so a stepson is a qualifying relative only through
  §152(d)(2)(H) (member of the household for the whole year), which is what the model does; §2(a)(1)(B)(i) names a "stepson" only
  as a dependent. Reading 9 now records this. (2018 and 2020 exemption amounts are zero, so the tax in those cases does not move.)
- Retirement-fund and health-insurance payments are wages (`tax_case_52`, `_47`, `_29`, `_94`, `_20`, `_32`): §3306(b)(2) as given lists only
  (A) sickness or accident disability and (C) death (paragraph (B) is absent from `statute.md`), and (b)(10) covers only death and
  disability retirement. A retirement bonus is not within them. No reason in the statute to change.
- No support test for qualifying relatives (`tax_case_11`, `_20`, `_29`): §152(d)(1) as given has no paragraph (C). Correct as modelled.
- Employer/wage dates and years (`tax_case_32`, `_58`, `_97`, `_68`, `_46`, `_12`): wages are counted by the calendar year paid, and
  "employer" uses the preceding year; service dates are not a statutory input. `service_from`/`service_to` exist where §3306(c)(21) needs them.
- Patient, student-nurse and similar exceptions affect the *employer's* §3301 tax, not the taxpayer's own return (`tax_case_74`, `_45`, `_13`).
- Nonresident alien's foreign income (`tax_case_44`): no rule in the statutes provided.
- `tax_case_14`, `_80`, `_94`, `_34`, `_75`: unstated income, age or relatives default as before (no income, unknown age); not a statutory question.
- `tax_case_9`, `_73`: a 40%/60% cost share and who a child lived with only matter for separate returns or head of household; the joint
  return decides the status under §1(a).

## Files changed

- `Law.lean`: person field `abode_with`; age requirement dropped from `parseCase`; new facts `age_not_given`, `other_person`,
  `abode_over_half_with`, `qc_age_of`; stage-1 rules for general qualifying-child relationship, the age assumption, `qc_of_other_pair`
  and its consequences; stage-2 negations turned into positive complements (stage-1 `compl`); stage-5 rules for the spouse and the spouse's
  qualifying children on a joint return; stage-6 rules for the spouse's additional amounts on a joint return; `amount`
  (exemption trace and the §151(d)(2) check per person); templates.
- `INPUT.md`: `born`, `abode_with`, the three flags, `relations` (`of` any person), `survivor_of_employee_died`, readings 2, 6, 7, new reading 9
  (old 9 is now 10), new section "Turning case text into facts".
- `tests/`: `t04`, `t20` expectations; new `t44` to `t47`.
