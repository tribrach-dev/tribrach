# Changes to `tax.py` / `INPUT.md`

The 4 training examples (`examples/ex1..4.json`) still give 27181, 62000, 19039, 0. All other behaviour is unchanged
unless the new input fields below are used (or a separate filer is "not married" under §7703(b), change 2).

## 1. Dependents of the spouse on a joint return — §1(a)(1), §151(c), §152 (incomplete)

* Notes: **tax_case_36** (had to re-run the model with Bob as the "taxpayer" to get Charlie as a dependent),
  **tax_case_73** (Charlie lives with Bob, entered as Alice's son "as an assumption"), **tax_case_2** (same:
  "assumed Charlie lived with both spouses"). Related, no change in result: tax_case_25, 21, 9, 79 (joint tax reported as one amount).
* Statute: on a joint return both spouses are "taxpayers" (the model already gave two personal exemptions, §151(b)/(d));
  §151(c) allows an exemption for each dependent "of the taxpayer", and §152 tests every relationship (§152(c)(2),
  (d)(2)), abode, age and "younger than the taxpayer" against the taxpayer concerned. The model only knew relatives of the
  person asked about, so a child of the *spouse* who lives only with the spouse could not be entered.
* Change: new relative field `of` (`"taxpayer"` default / `"spouse"`). A relative `of` the spouse is tested exactly like
  any relative but against the spouse (birth date, `is_dependent_of_another`), counts for the §151(c) exemption only if
  the spouses actually file jointly, and is ignored (with a trace line) otherwise. Such relatives are never used for
  §2(a) surviving spouse, §2(b) head of household or the §7703(b) test (those are about the taxpayer's own household).
* Not changed: the model still reports the whole joint tax as the tax of the person asked about (tax_case_79):
  §1(a) taxes the joint taxable income and the statute has no allocation rule. Now stated in INPUT.md.

## 2. §7703(b) does not reach §2(b) head of household (wrong reading)

* Note: **tax_case_78** (the model treated a separately filing spouse who lives apart from the spouse as unmarried
  everywhere, hence head of household, $11,587; the note computes $14,470 under §1(c)). Related, unchanged:
  tax_case_9, 14 (§7703(b) irrelevant there).
* Statute: §7703(b) applies only "for purposes of those provisions of this title which refer to this subsection".
  §1(c), §1(d), §63(g) (and §68(b)) refer to "section 7703", and §2(b) does not mention §7703 at all: §2(b)(1) asks
  whether the individual "is not married at the close of his taxable year" and §2(b)(2)(A)–(C) lists the only
  exceptions (legal separation, nonresident-alien spouse, spouse died in the year). INPUT.md's own rule ("applied to every
  provision that depends on 'married (as defined in section 7703)'") never covered §2(b).
* Change: `head_of_household` now uses legal marital status (§7703(a) + §2(b)(2)), not the §7703(b) result. A person
  who is "not married" only by §7703(b) is taxed under §1(c) with the $750 additional amounts and the
  §63(c)(2)(C) standard deduction; the trace says so. §1, §63, §68 and the exemption rules still use §7703(b) as before.

## 3. Spouse/parent/child employment exception depends on when the relationship existed — §3306(c)(5) (incomplete)

* Notes: **tax_case_14** (Bob worked Feb–Sep, the marriage began Oct 10: "exclusion might not apply"; the model could only
  say spouse yes/no). Related: tax_case_58, 86, 4, 68, 97 (the model had no place for service dates; none changed a result).
* Statute: §3306(c)(5)(A)/(B) except "service performed by an individual in the employ of his … spouse" and a child's
  service in the employ of a parent. That is a fact about the time of the service, not about the person for ever.
* Change: optional employee fields `relationship_start_date` / `relationship_end_date` and payment fields
  `service_from` / `service_to`. If given, only the share of the service (pro rata by days) performed while the
  relationship existed is excepted; the rest is ordinary employment. Without these fields nothing changes.

## Considered, not changed (no reason in the statute to change the model)

* **tax_case_51** (agricultural $20,000 test on capped vs uncapped pay): §3306(a)(2)(A) says "wages", a defined term
  that excludes pay above $7,000 per individual (§3306(b)(1)); where Congress meant uncapped cash it wrote "remuneration"
  (§3306(c)(1)(A)(i)). Both readings are now spelled out in INPUT.md; the model keeps wages for (a)(2) and remuneration
  for (c)(1).
* **tax_case_20, 29, 47, 52, 94** (retirement-fund / health-insurance payments): the statute provided has no such
  exclusion (tax_case_20's "§3306(b)(5)" is not in it); they remain ordinary remuneration, capped at $7,000.
* **tax_case_26, 32** (termination/retirement payments): §3306(b)(10) covers only death or disability retirement under a plan;
  unchanged.
* **tax_case_9, 73** (40/60 household cost split), 22, 35, 39, 49, 61, 64 (cost of household not stated): facts, the
  existing true/false `maintains_household` is what §2(b)'s "over half" needs.
* **tax_case_45, 74, 13, 89, 4, 19, 82, 98** (patient/student/Maryland/Caracas employment of the person asked about):
  §3301 taxes the employer, not the employee, so these facts do not enter the taxpayer's own tax.
* **tax_case_41, 44, 87, 90, 84, 59, 93, 62, 60, 46, 29, 71** and the rest: notes record only missing facts, a year typo
  (tax_case_71), or joint income that has to be put under one spouse; the readings (NRA standard deduction zero, §1(d) with
  the printed table, stepchild only through §152(d)(2)(H) and then not for head of household, surviving spouse only for
  the two preceding years, exemption phase-out) agree with the statute.
