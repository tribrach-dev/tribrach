# Changes to the model (tax.py / INPUT.md)

Notes are cited by their case id in `notes.json` (e.g. tax_case_36). The four training examples
(`examples/ex1-4.json`, = `train.json`) still reproduce: 27181, 62000, 19039, 0 (`./run_examples.sh`).
Only the wording of one trace line changed in ex2/ex3.

## 1. Joint return: dependents of the spouse count (§151(b)/(c), §152(c)(1)(B), §152(d)) — changed
Notes: tax_case_36 (model "tests dependents only against the named taxpayer's household"; Charlie
lived with Bob, was entered as Alice's qualifying relative, which wrongly needs "no income"),
tax_case_2 ("doesn't say Charlie lived with Alice, I assumed he did"), tax_case_73 (same assumption).
Reason: the model already reads a joint return as two "taxpayers" (each spouse gets an exemption and the
aged/blind additions, see 3 below; §63(f)(1)(B) only makes sense that way). Each spouse then has their own
dependents: §152(c)(1)(B) asks for the same abode "as the taxpayer", and §151(c) gives the exemption for
each dependent "of the taxpayer". A child living only with the husband is his qualifying child and so an
exemption on the joint return.
Change: on a joint return the dependent tests are run a second time for the spouse, and a person who is a
dependent of either spouse is one exemption. New person keys `relation_to_spouse` and
`abode_with_spouse` (defaults: same as the taxpayer's values). Head of household / surviving spouse (never
on a joint return) still use only the taxpayer's own dependents.

## 2. Joint return filed only for a refund (§152(c)(1)(E), §152(b)(2), §2(b)(1)(A)(i)) — added
Note: tax_case_48 ("no input for the §152(c)(1)(E) exception").
Reason: (c)(1)(E) excepts a joint return filed only for a claim of refund, so such a child can still be a
qualifying child; §152(b)(2) as given has no exception, so he is still not a dependent. §2(b)(1)(A)(i)
speaks of a "qualifying child ... as defined in §152(c)" and excludes him only if married at the close
*and* not a dependent by reason of (b)(2). So an unmarried-at-close child who filed a refund-only joint
return makes the taxpayer a head of household, though he gives no exemption.
Change: person key `joint_return_only_for_refund` (with `filed_joint_return`); if `married_at_close` the
child does not count (as before). Without the new key `filed_joint_return` behaves as before. (The old
dead test `married_close and joint_filed` in the head-of-household loop was removed.)

## 3. Unknown ages no longer stop the run (§152(c)(3)) — changed
Notes: tax_case_98, 99, 13, 35, 58, 60, 75, 77, 85, 87, 20, 11 (the sessions had to enter placeholder ages
5–40 and re-run to see whether the result moved; they never did).
Reason: the statute gives no age for an unstated fact; the model already assumed the taxpayer under 65 and
the child younger than the taxpayer. The dependent's own age was the one fact it refused to assume.
Change: if the dependent has neither `birth` nor `age_at_year_end` the "under 25" limb of (c)(3) is
assumed met (trace line says so). INPUT.md tells the user to give ages when the case does.

## 4. Tax years after 9999 (§1, §3301 years) — changed
Note: tax_case_71 (question asks about year 356472; python dates stop at 9999, the session substituted
2017).
Reason: nothing in the statutes limits the year; only year numbers matter (preceding years, 2018–2025).
Change: `year` may be any positive integer; year boundaries are clamped to 9999 internally while the real
number is used for all year comparisons, leap-year length and bare-`year` wage lines. Documented in INPUT.md.

## Documentation only (INPUT.md, "Reading choices")
* Retirement/bonus/health-insurance payments and payments after employment ended (tax_case_32, 47, 28, 20,
  94): the statute excludes only disability/sickness and death plan payments (§3306(b)(2)(A), (C); (B) is
  not in the text) and death/disability-retirement termination payments (b)(10); anything else that is
  remuneration for employment is wages. Use `payment_type: remuneration` (or `termination_payment` with
  another reason, e.g. retirement). A payment that is not remuneration for any service is left out.
* Relation chains between non-taxpayers (tax_case_11, 18): give the relation to the taxpayer; examples added.
* "No income" for a qualifying relative means any income, not income above the exemption amount, and there
  is no support test because §152(d)(1)(C) is not in the text (tax_case_18, 22, 24, 28, 31, 49, 58, 60, 62,
  72, 80, 93). Unchanged reading, now stated.

## Notes examined and left alone (no reason found in the statute to change the model)
* Joint return gives each spouse an exemption and an aged/blind amount although §151(b) grants the spouse's
  exemption only "if a joint return is not made" (tax_case_96, 63): the clause is for separate returns;
  on a joint return each spouse is "the taxpayer" under the first clause, and §63(f)(1)(B) (spouse's additional
  amount only if a §151(b) exemption is allowable) would be meaningless otherwise. Kept.
* §7703(b) applied to §1 but not §2(b) (tax_case_78): §1 refers to §7703 as a whole; §2(b) has its own
  rule in (b)(2). Kept.
* Stepchild only through §152(d)(2)(H) (tax_case_59): "child" in (c)(2)(A)/(d)(2)(A) is not "stepchild" (the
  statute names stepchildren separately in §2(a)(1)(B), (d)(2)(B), (D)). Kept.
* Agricultural/domestic employer tests, non-cash agricultural wages, survivor payments after the year of
  death, penal service, parent/child/spouse employees, $7,000 cap shared across lines (tax_case_4, 12, 15,
  27, 46, 49, 51, 54, 68, 72, 86, 92, and others): the model follows the text. Kept.
* Gross income is an input, never computed from wages (many notes): the statutes do not define it. Kept.
* Missing facts defaulting to "household not maintained / not over half the cost" (tax_case_10, 13, 25, 48,
  61, 93): a fact the statute makes a condition for head of household; absent fact = not shown. Kept (the
  trace states the status).
* Notes with no model issue: tax_case_42, 100, 56, 3, 79, 21, 89, 6, 29, 84, 17, 43, 65, 74, 9, 38, 87, 82,
  75, 45, 52, 20, 11 (beyond the above).
