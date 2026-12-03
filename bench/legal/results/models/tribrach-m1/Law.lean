import Law.Amount

/-!
# Tax statutes as a Tribrach model

The statutes (§1, §2, §63, §68, §151, §152, §3301, §3306, §7703) are in
`statute.md`. Layout:

* `Law/Basics.lean`: dates and money.
* `Law/Input.lean`: reads the case JSON (format: `INPUT.md`).
* `Law/Facts.lean`: turns a case into given facts (calendar and counting only).
* `Law/Rules.lean`: the status questions as rules named after their subsections.
* `Law/Amount.lean`: the arithmetic, with a trace line per step.

`./why <case.json>` decides the case: statuses with why trees, then the amount.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

def encode (j : Json) : Except String (List Fact) := do
  Law.encodeCase (← Law.Case.parse j)

def rules : List Rule := Law.allRules

/-- Sentences for the facts a why tree mentions. -/
def baseTemplates : Templates := [
  ("taxpayer", "$1 is the taxpayer"),
  ("individual", "$1 is an individual"),
  ("person", "$1 is a person"),
  ("calendar_year", "the taxable year is the calendar year $1"),
  ("preceding_calendar_year", "$2 is the calendar year before $1"),
  ("taxable_year_2018_through_2025", "$1's taxable year begins after Dec 31, 2017 and before Jan 1, 2026"),
  ("nonresident_alien", "$1 is a nonresident alien at some time in the taxable year"),
  ("blind", "$1 is blind"),
  ("aged", "$1 has attained age 65 before the close of the taxable year"),
  ("has_no_income", "$1 has no gross income for the year"),
  ("joint_return_filed", "$1 made a joint return with a spouse"),
  ("joint_return_not_only_for_refund", "$1 made a joint return other than only for a claim of refund"),
  ("rel", "$1 is the $2 of $3"),
  ("meets_age_requirements", "$1 is younger than $2 and under 25 at the end of the year"),
  ("marriage_began", "$1's marriage to $2 had begun by the determination date"),
  ("spouse_alive_at_determination", "$2 was living at the determination date of $1's marital status"),
  ("divorce_decree", "$1 and $2 are divorced by decree"),
  ("separation_decree", "$1 and $2 are legally separated by decree of separate maintenance"),
  ("was_spouse_during_year", "$1 was $2's spouse at some time in the year (without regard to §7703)"),
  ("spouse_not_a_member_last_six_months", "$2 is not a member of $1's household in the last 6 months of the year"),
  ("spouse_died_in_preceding_two_years", "$1's spouse $2 died in one of the two years before the taxable year"),
  ("joint_return_could_have_been_made", "$1 and $2 could have made a joint return for the year $2 died"),
  ("remarried_before_close", "$1 remarried before the close of the taxable year"),
  ("same_abode_over_half_year", "$1 and $2 had the same principal place of abode for more than half the year"),
  ("same_abode_all_year", "$1 and $2 had the same principal place of abode all year, in $1's household"),
  ("maintains_home_over_half_year_for", "$1 maintains a home (over half the cost) that is $2's principal abode for more than half the year"),
  ("maintains_home_all_year_for", "$1 maintains a home (over half the cost) that is $2's principal abode all year"),
  ("maintains_household_all_year_for", "$1 maintains a household (over half the cost) that is $2's principal abode all year"),
  ("elects_joint_return", "$1 makes a single return jointly with his spouse"),
  ("files_separate_return", "$1 files a separate return"),
  ("elects_to_itemize", "$1 elects to itemize deductions"),
  ("spouse_itemizes", "$1's spouse itemizes deductions"),
  -- marriage
  ("married", "$1 is married to $2 (§7703)"),
  ("married_to_someone", "$1 is married (§7703(a))"),
  ("married_individual", "$1 is a married individual (§7703)"),
  ("unmarried_individual", "$1 is not a married individual (§7703)"),
  ("living_apart_unmarried", "$1 is not considered married (§7703(b))"),
  ("not_married_for_head_of_household", "$1 is not married at the close of the taxable year (§2(b))"),
  ("child_excluded_for_head_of_household", "$1 is married and made a joint return, so is not a qualifying child for §2(b)(1)(A)(i)"),
  -- dependents
  ("qc_relationship", "$1 bears a qualifying-child relationship to $2"),
  ("qualifying_child", "$1 is a qualifying child of $2"),
  ("is_qualifying_child_of_someone", "$1 is a qualifying child of some taxpayer"),
  ("qualifying_child_of_other", "$1 is a qualifying child of a taxpayer who is not named in the case"),
  ("qr_relationship", "$1 bears a qualifying-relative relationship to $2"),
  ("qualifying_relative_by_relationship", "$1 is a qualifying relative of $2 by relationship"),
  ("qualifying_relative_by_household", "$1 is a qualifying relative of $2 as a member of the household"),
  ("qualifying_relative", "$1 is a qualifying relative of $2"),
  ("dependent_candidate", "$1 could be a dependent of $2"),
  ("claimant_barred", "$1 is himself a dependent of another taxpayer, so has no dependents (§152(b)(1))"),
  ("dependent", "$1 is a dependent of $2"),
  ("is_dependent_of_another", "$1 is a dependent of another taxpayer"),
  ("dependent_not_only_by_household", "$1 is a dependent of $2 other than only through §152(d)(2)(H)"),
  ("son_or_daughter", "$1 is a son, stepson, daughter or stepdaughter of $2"),
  -- status
  ("surviving_spouse", "$1 is a surviving spouse (§2(a))"),
  ("head_of_household", "$1 is a head of household (§2(b))"),
  ("files_joint", "$1 makes a joint return with his spouse"),
  ("filing_status", "$1's tax is determined under the rates for: $2"),
  -- deductions
  ("takes_standard_deduction", "$1 does not itemize, so takes the standard deduction (§63(b))"),
  ("standard_deduction_zero", "$1's standard deduction is zero (§63(c)(6))"),
  ("basic_standard_deduction", "$1's basic standard deduction is of the kind: $2"),
  ("basic_deduction_limited", "$1's basic standard deduction is limited as a dependent (§63(c)(5))"),
  ("special_dollar_amounts", "the 2018-2025 dollar amounts of §63(c)(7) apply to $1"),
  ("additional_amount", "$1 has an additional standard deduction amount: $2"),
  ("higher_additional_amount", "$1's additional amounts are the higher ones of §63(f)(3)"),
  ("exemption_for", "$1 has a personal exemption for $2 ($3)"),
  ("exemption_amount_zero", "the exemption amount for $2 (on $1's return) is zero because $2 is another taxpayer's dependent"),
  ("exemption_amount_zero_year", "the exemption amount is zero for $1's taxable year (2018-2025)"),
  ("itemized_limitation_off", "the §68 limit on itemized deductions does not apply to $1's year"),
  -- employment and wages
  ("employer_kind", "the employer is of kind: $1"),
  ("employer_is_american", "the employer is an American employer"),
  ("payment", "$1 is a payment to an employee"),
  ("service_kind", "the service for $1 is of kind: $2"),
  ("paid_in_year", "$1 was paid in $2"),
  ("service_in_year", "the service for $1 was performed in $2"),
  ("living_at_determination", "$1 was living at the determination date of marital status"),
  ("payment_of_kind", "$1 is a payment of kind: $2"),
  ("paid_in_cash", "$1 was paid in cash"),
  ("paid_in_other_medium", "$1 was paid in a medium other than cash"),
  ("performed_in_united_states", "the service for $1 was performed within the United States"),
  ("performed_outside_united_states", "the service for $1 was performed outside the United States"),
  ("performed_in_contiguous_country_with_agreement", "the service for $1 was performed in a contiguous country with an unemployment-compensation agreement"),
  ("employee_is_us_citizen", "the employee paid by $1 is a citizen of the United States"),
  ("status_during_service", "when the service for $1 was performed, the employee was: $2"),
  ("employee_is_parent_of_employer", "the employee paid by $1 is the employer's parent"),
  ("employee_is_spouse_of_employer", "the employee paid by $1 is the employer's spouse"),
  ("employee_is_child_under_21_of_employer", "the employee paid by $1 is the employer's child under 21"),
  ("remuneration_not_in_course_of_business", "$1 is for service not in the course of the employer's trade or business"),
  ("paid_under_employer_plan", "$1 is paid under a plan established by the employer"),
  ("terminated_by_death_or_disability_retirement", "$1 is paid on termination because of death or disability retirement"),
  ("would_have_been_paid_anyway", "$1 would have been paid even without the termination"),
  ("paid_to_survivor_or_estate_after_year_of_death", "$1 is paid to a survivor or estate after the calendar year of the employee's death"),
  ("ag_cash_20000", "in $1 the employer paid 20,000 dollars or more in cash to agricultural laborers"),
  ("domestic_cash_1000", "in $1 the employer paid 1,000 dollars or more in cash for domestic service"),
  ("ten_weeks_with_an_employee", "in $1 the employer had an employee on days in 10 different weeks"),
  ("ten_weeks_with_5_agricultural_employees", "in $1 the employer had 5 or more agricultural employees on days in 10 different weeks"),
  ("ag_labor_for_qualifying_person", "the agricultural labor for $1 was for a person described in §3306(c)(1)(A)"),
  ("domestic_service_for_qualifying_person", "the domestic service for $1 was for a person who paid 1,000 dollars or more in cash"),
  ("excepted_from_employment", "the service for $1 is excepted from employment (§3306(c))"),
  ("in_employment", "the service for $1 is employment (§3306(c))"),
  ("wage_exclusion", "$1 is not wages by §3306(b) paragraph $2"),
  ("excluded_from_wages", "$1 is excluded from wages by a paragraph of §3306(b)"),
  ("wage_remuneration", "$1 is remuneration that counts as wages (§3306(b))"),
  ("wages_1500", "in $1 the employer paid wages of 1,500 dollars or more"),
  ("ag_wages_20000", "in $1 the employer paid wages of 20,000 dollars or more for agricultural labor"),
  ("domestic_cash_wages_1000", "in $1 the employer paid cash wages of 1,000 dollars or more for domestic service"),
  ("employer_general", "$1 is an employer under §3306(a)(1)"),
  ("employer_agricultural", "$1 is an employer of agricultural labor under §3306(a)(2)"),
  ("employer_domestic", "$1 is an employer of domestic service under §3306(a)(3)"),
  ("employer", "$1 is an employer (§3306(a)), so owes the §3301 tax"),
  ("wages_taxed", "$1 owes the §3301 tax on wages for $2 service")
]

/-- Each `settled_X` fact records what the earlier stage decided about `X`. -/
def frozenTemplates : Templates :=
  (Law.stages.flatMap (·.freeze)).filterMap (fun (p, fp) =>
    (baseTemplates.find? (fun t => t.1 == p)).map (fun t => (fp, t.2)))

def templates : Templates := baseTemplates ++ frozenTemplates

def decisions : List String := [
  "filing_status", "surviving_spouse", "head_of_household", "files_joint", "married", "living_apart_unmarried",
  "qualifying_child", "qualifying_relative", "dependent",
  "takes_standard_deduction", "standard_deduction_zero", "basic_standard_deduction", "additional_amount",
  "higher_additional_amount", "exemption_for", "exemption_amount_zero",
  "excepted_from_employment", "in_employment", "wage_exclusion", "wage_remuneration",
  "employer", "wages_taxed"]

def amount (j : Json) (decided : List Fact) : Except String (Int × List String) :=
  Law.totalTax j decided

def model : SpecModel := { encode, rules, templates, decisions }
