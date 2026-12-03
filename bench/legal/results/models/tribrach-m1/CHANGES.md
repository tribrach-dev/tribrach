# Changes to the model

Source: the 64 notes in `../notes.json` (cases are cited as `n<N>` for `tax_case_<N>`), read against
`../statute.md`. The four given examples (`examples/ex1`-`ex4`, `../train.json`) still give 27181,
62000, 19039 and 0. `./check.sh` passes on all 14 cases: the 8 earlier ones and 6 new ones in
`examples/more/` (expected values worked out by hand from the statute). `INPUT.md` is updated.

Every decision below is from the statute text alone. The notes only say where to look.

## Changes

### 1. On a joint return both spouses are "the taxpayer" (§151(b), (c); §63(f)(1)(A), (2)(A))

**Notes:** n36 and n73 doubt it explicitly, with the alternative figures. n47, n60, n62, n29 and n23 apply
the old reading (one exemption per joint return, no age or blindness amount for the spouse, a dependent
of the spouse not counted). n2 says the same of a child who is a dependent of both parents.

**Before:** a joint return got one exemption (the named taxpayer's), exemptions only for the named
taxpayer's dependents, and no additional standard deduction for the spouse.

**Now:** a joint return gets
- an exemption for each spouse (rule "§151(b), §1(a)(1) joint return: each spouse is a taxpayer");
- one exemption for each dependent of either spouse, counted once;
- the §63(f)(1)(A) and (2)(A) amounts for each spouse's own age and blindness.

The "additional exemption for the spouse" and the §63(f)(1)(B), (2)(B) amounts stay for separate
returns only.

**Why (statute):**
- §1(a)(1) imposes the tax on *every* married individual who makes a single return jointly, so each
  spouse is a taxpayer on it.
- §151(b) gives the spouse an *additional* exemption only "if a joint return is not made". That
  condition has a purpose only if a spouse on a joint return already has an exemption as "the
  taxpayer". On the old reading a couple filing jointly got fewer exemptions than the same couple
  filing separately, for a spouse with no income.
- §63(f)(1)(B) and (2)(B) apply only where an exemption is allowable "under section 151(b)" for the
  spouse. They are the separate-return cases. The joint-return spouse comes under (A), "for himself".
- No train example changes: ex1 has no income, and ex2-ex4 are not joint returns.

**Effect:** joint cases with a second spouse, a dependent of the second spouse, or an aged or blind
second spouse (n2, n23, n29, n36, n47, n60, n62, n73) go down by the extra exemptions and amounts. Years
2018-2025 have exemption amount zero, so only the standard deduction additions matter there. Phase-out
(§151(d)(3)) and the §151(d)(2) rule apply to the added spouse's exemption as before.

Files: `Law/Rules.lean` stage 7 (4 rules), `Law/Amount.lean` (exemption label), `INPUT.md` (readings),
test `examples/more/joint_spouse_taxpayer.json`.

### 2. A missing birth date no longer stops the model, and no date has to be invented (§152(c)(3))

**Notes:** n7, n11, n13, n18, n20, n26, n27, n35, n40, n49, n51, n53, n58, n60, n61, n64, n70, n72, n75,
n77, n80, n85, n86, n87, n93, n94, n98, n99. Each says the case gave no age and the model would not run
without a birth date, so the session wrote a placeholder. n11, n18, n27 and n45 also turned a "since"
date into a birth date. n7, n35, n77, n85 and n98 tried several dates because the answer could depend on
the one they invented.

**Before:** `born` was required for anyone with a child-type relationship (error otherwise).

**Now:**
- With no `born` or `age`, the age test of §152(c)(3) is *not met*, and the trace prints a `note:` line
  saying so. The person can still be a qualifying relative. This is the model's rule for anything the
  case does not say (INPUT.md: "no / zero / absent").
- New person key `child_age_ok` (true or false) states the age test when the case says "young" or
  "adult" without a date.
- A `since` key on a relationship is accepted and ignored. The statute attaches no date to a
  relationship, and INPUT.md now says a `since` date is not a birth date.

**Why (statute):** §152(c)(1)(C) and (3) are conditions of a qualifying child. If the case gives
nothing to satisfy them, they are not shown. Making up a date adds a fact the case does not contain.

Files: `Law/Input.lean`, `Law/Facts.lean` (`unknownAgePairs`), `Law/Amount.lean` (trace note), `INPUT.md`,
tests `unknown_age.json` and `unknown_age_default.json`.

### 3. A qualifying child of a taxpayer who is not in the case (§152(d)(1)(D))

**Notes:** n70. Bob lives with his parents, and the model made him Alice's qualifying relative as well.
The session saw that (d)(1)(D) excludes him and could not say it. (n59 got the right answer only
because the other parent was in the case.)

**Before:** "qualifying child of any other taxpayer" was derived only from people named in the case.

**Now:** person key `qualifying_child_of_other_taxpayer`. Rule "§152(d)(1)(D) a qualifying child of some
other taxpayer, who is not named in the case" feeds the same `is_qualifying_child_of_someone` fact as
the in-case rule.

**Why (statute):** (d)(1)(D) says "of such taxpayer or of any other taxpayer", with no requirement that
the other taxpayer be in the case.

Files: `Law/Input.lean`, `Law/Facts.lean`, `Law/Rules.lean` stage 1, `Law.lean` (template), `INPUT.md`,
test `child_of_other_taxpayer.json`.

### 4. The election to itemize can be left open (§63(a), (b))

**Notes:** n6 ("allowed" deduction, case does not say she itemizes; assumed she does) and n12 (assumed
itemizing beats the standard deduction because the trace showed no standard-deduction figure to compare).

**Before:** the model took the standard deduction unless `itemize: true`. The author had to guess which
is larger.

**Now:** `return.itemize` may be `"if_better"`. The taxpayer itemizes only if the itemized deductions (after §68) are
larger than the standard deduction (ties: standard). The trace prints both figures. `true`, `false` and
the default behave as before.

**Why (statute):** §63(b) makes itemizing an election ("does not elect to itemize"). A case that states
itemized deductions but not the election leaves it open, and the election can only lower the tax.

Files: `Law/Input.lean`, `Law/Amount.lean` (standard deduction and itemized deduction are now both computed
first), `INPUT.md`, tests `itemize_if_better.json` and `itemize_if_better_std.json`.

## Documentation only (INPUT.md)

The model's rule was right in each of these, but sessions doubted it or could not find it.

| Point | Notes | Statute | INPUT.md |
|---|---|---|---|
| A joint return's tax is one tax: the model returns the tax on the whole return and does not split it | n2, n9, n79 | §1(a)(1) imposes one tax on the joint taxable income. Nothing allocates it between spouses. | Readings: joint return |
| Any gross income disqualifies a qualifying relative; there is no $2,000 threshold | n40, n72, n80, n58 (they reasoned "over the exemption amount") | §152(d)(1)(B): "has no income" | `gross_income` row |
| "Entitled to a deduction" under §151 is satisfied when the exemption amount is zero or phased out | n78 (also n6, n40, n70) | §2(a)(1)(B)(ii), §2(b)(1)(A)(ii), §7703(b)(1) say "entitled to a deduction". §151(c) allows it; (d) sets the amount. Example ex2 (2019, surviving spouse, exemption zero) needs this reading. | Readings |
| No deduction for wages or support paid; enter only the deductions the case states | n52, n81, n20, n94 | the provided text has no such deduction in §63(a), (d) | Readings |
| Health or hospital insurance and retirement-fund payments stay wages; `sickness_accident_plan` is for disability pay and its premiums | n20, n29, n47, n52, n94 | §3306(b)(2) names (A) sickness or accident *disability* and (C) death only; there is no (B) or other paragraph for them | `kind` row |
| Termination for any reason other than death or disability retirement is wages | n32 | §3306(b)(10)(A) | `termination_reason` row |
| No support test for a qualifying relative | n18, n29, n49, n53, n93, n94, n99 | §152(d)(1) has no subparagraph (C) in the statute | Readings |

## Looked at, no change

- **Plan default** (n26). `under_employer_plan` defaults to true, so the $298 disability-retirement payment
  is excluded. §3306(b)(10)(B) needs a plan, and the statute neither gives nor denies one for a case
  that is silent. The note flags a $109 difference but gives no reading of the text that settles it.
  Left as it was.
- **Who maintains the home when the case does not say** (n3, n25, n35, n39, n64, n87). The model's rule for
  anything not said is "no", and `maintained_by` / `cost_percent` exist to say it. n59's joint
  maintenance is not needed (§7703(b)(3) fails whoever maintains it).
- **Facts that belong to someone else's tax or to no rule** (n3 onset of blindness; n4, n19, n58, n92 city and
  state; n45, n74, n89 patient or student status of an employee who is not the taxpayer; n68 income
  the taxpayer received; n81, n82 a payer's excise tax; n14 a farm worker who is the spouse; n71 a
  garbled year). None changes the taxpayer's tax under the statute.
- **Weeks for the 10-day employer test** (n83) were counted by hand, which works. A date list could be
  added later; no note shows a wrong answer.
- **Dependent on a joint return who is also a dependent of another taxpayer** and **the circular-claim
  rule**: no note questions them.
- **Stepchild, adoption** (n25, n37): §152(c)(2)(A) says "child", and the text has no adoption or
  stepchild clause outside §2(a)(1)(B) and §152(d)(2)(H). Unchanged.
