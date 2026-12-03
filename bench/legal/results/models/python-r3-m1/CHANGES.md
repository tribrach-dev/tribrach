# Changes to the model (tax.py / INPUT.md)

The 55 notes were read and grouped (only 55 of the 96 cases left a note). Most
notes report facts the case left open (ages, who pays the household cost,
income of a relative, marital status) and the defaults chosen for them; those
defaults are documented and the notes show no statutory reason to doubt them.
Four small changes were made; four readings that notes questioned were checked
against the statute and kept.

## Changes

### 1. Abode measured against the spouse's household; qualifying child of the spouse blocks §152(d)(1)(D) — §152(c)(1)(B), §152(d)(1)(D)
* Notes: **36** (child lives with Bob, Alice has another abode; the single `abode` field made Charlie a qualifying child of both); supporting: 11, 70 (qualifying relative vs. qualifying child of another taxpayer).
* Statute: §152(c)(1)(B) tests the abode "of the taxpayer"; §152(d)(1)(D) bars a qualifying relative who is a qualifying child "of any other taxpayer" — a spouse filing separately is another taxpayer.
* Model: new person key `abode_with_spouse` (default = `abode`), used when the spouse's dependents are tested. A person who is a qualifying child of the spouse is no longer a qualifying relative of the taxpayer (and vice versa), derived from the data (new helpers `_qc_tests`, `_other_taxpayer_qc`). The qualifying-child tests were moved into `_qc_tests` unchanged. Results of cases without `abode_with_spouse` are unchanged except where a person is a qualifying child of the spouse only by age/relationship data.

### 2. Unnamed spouse — §7703 / §1(a)
* Notes: **29, 46** (placeholder person had to be invented).
* A marriage without `spouse` now creates the placeholder person "Spouse" (traced) instead of an input error.

### 3. "Under an employer plan" also required for §3306(b)(2) — §3306(b)(2)
* Notes: **26** (used `under_employer_plan=false` to keep a payment taxable), supporting 29, 47, 52 (payments "under a plan").
* Statute: (b)(2) excludes payments "under a plan or system established by an employer which makes provision for his employees generally ...", as (b)(10)(B) does. The model checked the plan only for (b)(10). `sickness_or_accident_plan` and `death_plan` payments are now excluded only if `under_employer_plan` (default true, so existing inputs are unaffected).

### 4. INPUT.md clarified (no behaviour change)
Notes **4, 97, 68, 94, 92, 82** (believed there is no payment-date / place-of-work field), **52, 97** (no employee/contractor field), **45, 74, 12, 37, 89** (facts with no field), **62** (age without a birth date), **25, 2, 79, 21, 73, 9** (joint tax cannot be split), **92** (itemize vs. standard deduction). INPUT.md now states: wages belong to the year the payment is *paid* (`date`/`year`), `service_date` only feeds period flags; `location` is the place of work; `is_employee: false` is the contractor case; adoption = `child`; the taxpayer accepts `age_at_year_end` / `age_65_or_older`; the joint-return tax is reported whole; the itemize election is an input; health insurance and retirement-fund payments are ordinary remuneration under §3306(b).

## Checked and deliberately not changed

* **Spouse exemption / aged-blind amounts on a joint return (note 42; also 62, 47) — §151(b), §63(f)(1)(B).** The note reads §151(b) literally (one exemption on a joint return). The text gives "the taxpayer" an exemption and adds the *spouse's* exemption only "if a joint return is not made", which only makes sense if each joint filer is a taxpayer entitled to their own exemption (otherwise the spouse would be counted twice on a separate return and never on a joint one). Each spouse is therefore a "taxpayer" under §151(b), §63(f)(1)(A) and the model's reading stays.
* **Joint tax not split between spouses (notes 25, 2, 79, 21, 73, 9, 38, 29, 47).** §1(a) imposes a single tax on the joint taxable income; nothing allocates it. Kept (now documented).
* **§7703(b) when the exemption amount is zero (note 78).** The deduction under §151(c) is "allowable" even at $0 (§151(d)(2), (d)(5) say the *amount* is zero), so the child still counts for §7703(b), §2(b) and §63(c)(5). Kept.
* **Qualifying relative requires "no income" (notes 35, 72 speak of the exemption amount).** §152(d)(1)(B) says no income, not income below the exemption amount; the model follows the statute. Kept.
* **Health insurance / retirement payments (notes 20, 29, 47, 52).** §3306(b)(2) has only (A) sickness or accident disability and (C) death (no medical-expense clause), and no retirement-plan exclusion, so these stay ordinary remuneration; whether a payment is for employment at all is decided by the case author (leave it out). Retirement for age is not within (b)(10) (note 32). Kept.
* **Gross income, deductibility of payments to employees, §170, support test (many notes).** The statute file contains no §61/§162/§170/support rule; gross income stays an input. Kept.
* **Defaults for open facts (ages, household cost share, relative's income, marital status).** Not contradicted by any statute text; kept.

## Verification
`sh run_examples.sh`: ex1–ex4 reproduce train.json (27181, 62000, 19039, 0). Ad hoc inputs checked: child living only with the spouse (joint return and spouse becomes qualifying-child claimant), unnamed spouse, nonresident-alien spouse, a sickness-plan payment with `under_employer_plan: false` (now wages).
