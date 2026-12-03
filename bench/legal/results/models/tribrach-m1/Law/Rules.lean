import SpecKit
import Law.Basics

/-!
# The statutes as rules

Every rule is named after the subsection it comes from, so a why tree cites
the statute. The rules are grouped in *stages*. A rule may say "unless" only
about a fact that no rule derives, so when a later stage needs "not X" for an
`X` that an earlier stage derives, the case encoder runs the earlier stages
first and records the result as a given fact `settled_X` (see `Stage.freeze`
and `Law.encode`). Everything else (dates, ages, day counts, dollar
thresholds) is computed from the case by the encoder and given to the rules as
plain facts such as `meets_age_requirements Charlie Alice`.

Stages, in order:

1. marriage (§7703(a)) and qualifying child (§152(c))
2. qualifying relative (§152(d)) and who could be a dependent (§152(a))
3. dependents (§152(b)) and the living-apart rule (§7703(b))
4. marital status, surviving spouse (§2(a))
5. head of household (§2(b)) and joint returns
6. filing status (§1)
7. standard deduction (§63), exemptions (§151), itemizing
8. employment and wages (§3306(b), (c))
9. employer and the tax on wages (§3306(a), §3301)
-/

namespace Law

open Tribrach.Logic SpecKit

/-- A rule with a name, a head, positive conditions and "unless" conditions. -/
def r (name : String) (head : Atom) (body : List Atom) (neg : List Atom := []) : Rule :=
  { name, head, body, neg }

structure Stage where
  rules : List Rule
  /-- derived predicate ↦ the given predicate that records it for later "unless" -/
  freeze : List (String × String) := []
  /-- marks stages after which the encoder adds computed facts (`barred`, `wages`) -/
  tag : String := ""

/-! ## 1. Marriage and qualifying child -/

def stage1 : Stage := {
  rules := [
    r "§7703(a)(1)-(2) married at the determination date, and not legally separated"
      (atom "married" [v "P", v "S"])
      [atom "marriage_began" [v "P", v "S"], atom "living_at_determination" [v "P"],
       atom "spouse_alive_at_determination" [v "P", v "S"]]
      [atom "divorce_decree" [v "P", v "S"], atom "separation_decree" [v "P", v "S"]],
    r "§7703(a)(1) married to someone"
      (atom "married_to_someone" [v "P"])
      [atom "married" [v "P", v "S"]],
    r "§152(c)(2)(A) a child of the taxpayer"
      (atom "qc_relationship" [v "Y", v "X"])
      [atom "rel" [v "Y", c "child", v "X"]],
    r "§152(c)(2)(A) a descendant of such a child"
      (atom "qc_relationship" [v "Y", v "X"])
      [atom "rel" [v "Y", c "descendant_of_child", v "X"]],
    r "§152(c)(2)(B) a brother or sister of the taxpayer"
      (atom "qc_relationship" [v "Y", v "X"])
      [atom "rel" [v "Y", c "sibling", v "X"]],
    r "§152(c)(2)(B) a stepbrother or stepsister of the taxpayer"
      (atom "qc_relationship" [v "Y", v "X"])
      [atom "rel" [v "Y", c "stepsibling", v "X"]],
    r "§152(c)(2)(B) a descendant of a brother or sister (a niece or nephew)"
      (atom "qc_relationship" [v "Y", v "X"])
      [atom "rel" [v "Y", c "niece_nephew", v "X"]],
    r "§152(c)(2)(B) a descendant of a brother, sister, stepbrother or stepsister"
      (atom "qc_relationship" [v "Y", v "X"])
      [atom "rel" [v "Y", c "descendant_of_sibling", v "X"]],
    r "§152(c)(1) qualifying child: relationship, same abode over half the year, age, no joint return"
      (atom "qualifying_child" [v "Y", v "X"])
      [atom "qc_relationship" [v "Y", v "X"], atom "same_abode_over_half_year" [v "X", v "Y"],
       atom "meets_age_requirements" [v "Y", v "X"]]
      [atom "joint_return_not_only_for_refund" [v "Y"]],
    r "§152(d)(1)(D) a qualifying child of some taxpayer"
      (atom "is_qualifying_child_of_someone" [v "Y"])
      [atom "qualifying_child" [v "Y", v "X"]],
    r "§152(d)(1)(D) a qualifying child of some other taxpayer, who is not named in the case"
      (atom "is_qualifying_child_of_someone" [v "Y"])
      [atom "qualifying_child_of_other" [v "Y"]]
  ]
  freeze := [("married_to_someone", "settled_married_to_someone"),
             ("is_qualifying_child_of_someone", "settled_qualifying_child_of_someone")]
}

/-! ## 2. Qualifying relative, dependent candidates -/

def qrRel (name : String) (kind : String) : Rule :=
  r name (atom "qr_relationship" [v "Y", v "X"]) [atom "rel" [v "Y", c kind, v "X"]]

def stage2 : Stage := {
  rules := [
    qrRel "§152(d)(2)(A) a child of the taxpayer" "child",
    qrRel "§152(d)(2)(A) a descendant of a child of the taxpayer" "descendant_of_child",
    qrRel "§152(d)(2)(B) a brother or sister" "sibling",
    qrRel "§152(d)(2)(B) a stepbrother or stepsister" "stepsibling",
    qrRel "§152(d)(2)(C) the father or mother" "parent",
    qrRel "§152(d)(2)(C) an ancestor of the father or mother" "ancestor",
    qrRel "§152(d)(2)(D) a stepfather or stepmother" "stepparent",
    qrRel "§152(d)(2)(E) a son or daughter of a brother or sister" "niece_nephew",
    qrRel "§152(d)(2)(F) a brother or sister of the father or mother" "aunt_uncle",
    qrRel "§152(d)(2)(G) a son-in-law, daughter-in-law, father-in-law, mother-in-law, brother-in-law or sister-in-law" "in_law",
    r "§152(d)(1) qualifying relative by relationship (paragraph (2)(A)-(G)), no income, not a qualifying child"
      (atom "qualifying_relative_by_relationship" [v "Y", v "X"])
      [atom "qr_relationship" [v "Y", v "X"], atom "has_no_income" [v "Y"]]
      [atom "settled_qualifying_child_of_someone" [v "Y"]],
    r "§152(d)(2)(H) a member of the taxpayer's household with the same principal place of abode, not a former or present spouse"
      (atom "qualifying_relative_by_household" [v "Y", v "X"])
      [atom "same_abode_all_year" [v "X", v "Y"], atom "has_no_income" [v "Y"]]
      [atom "settled_qualifying_child_of_someone" [v "Y"], atom "was_spouse_during_year" [v "Y", v "X"]],
    r "§152(d)(1) qualifying relative (by relationship)"
      (atom "qualifying_relative" [v "Y", v "X"])
      [atom "qualifying_relative_by_relationship" [v "Y", v "X"]],
    r "§152(d)(1) qualifying relative (member of household)"
      (atom "qualifying_relative" [v "Y", v "X"])
      [atom "qualifying_relative_by_household" [v "Y", v "X"]],
    r "§152(a)(1) a qualifying child is a dependent unless a joint return was made (§152(b)(2))"
      (atom "dependent_candidate" [v "Y", v "X"])
      [atom "qualifying_child" [v "Y", v "X"]]
      [atom "joint_return_filed" [v "Y"]],
    r "§152(a)(2) a qualifying relative is a dependent unless a joint return was made (§152(b)(2))"
      (atom "dependent_candidate" [v "Y", v "X"])
      [atom "qualifying_relative" [v "Y", v "X"]]
      [atom "joint_return_filed" [v "Y"]]
  ]
  tag := "barred"   -- the encoder adds `claimant_barred` (§152(b)(1)): see `Law.barredClaimants`
}

/-! ## 3. Dependents, living apart -/

def stage3 : Stage := {
  rules := [
    r "§152(b)(1) a dependent: the claimant is not himself a dependent of another taxpayer"
      (atom "dependent" [v "Y", v "X"])
      [atom "dependent_candidate" [v "Y", v "X"]]
      [atom "claimant_barred" [v "X"]],
    r "§152(b)(1) a dependent of another taxpayer is treated as having no dependents"
      (atom "is_dependent_of_another" [v "Y"])
      [atom "dependent" [v "Y", v "X"]],
    r "§152(a)(1) a dependent who is a qualifying child (not only through §152(d)(2)(H))"
      (atom "dependent_not_only_by_household" [v "Y", v "X"])
      [atom "dependent" [v "Y", v "X"], atom "qualifying_child" [v "Y", v "X"]],
    r "§152(d)(2)(A)-(G) a dependent qualifying relative by relationship (not only through §152(d)(2)(H))"
      (atom "dependent_not_only_by_household" [v "Y", v "X"])
      [atom "dependent" [v "Y", v "X"], atom "qualifying_relative_by_relationship" [v "Y", v "X"]],
    r "§2(a)(1)(B)(i) a son or daughter"
      (atom "son_or_daughter" [v "C", v "X"])
      [atom "rel" [v "C", c "child", v "X"]],
    r "§2(a)(1)(B)(i) a stepson or stepdaughter"
      (atom "son_or_daughter" [v "C", v "X"])
      [atom "rel" [v "C", c "stepchild", v "X"]],
    r "§7703(b) a married individual living apart, filing separately, who keeps up a home for a dependent child, is not considered married"
      (atom "living_apart_unmarried" [v "P"])
      [atom "married" [v "P", v "S"], atom "files_separate_return" [v "P"],
       atom "maintains_home_over_half_year_for" [v "P", v "C"], atom "dependent" [v "C", v "P"],
       atom "son_or_daughter" [v "C", v "P"],
       atom "spouse_not_a_member_last_six_months" [v "P", v "S"]]
  ]
  freeze := [("is_dependent_of_another", "settled_is_dependent_of_another"),
             ("living_apart_unmarried", "settled_living_apart_unmarried")]
}

/-! ## 4. Marital status, surviving spouse -/

def stage4 : Stage := {
  rules := [
    r "§7703(a), (b) a married individual"
      (atom "married_individual" [v "P"])
      [atom "married_to_someone" [v "P"]]
      [atom "settled_living_apart_unmarried" [v "P"]],
    r "§7703(a)(1) not married at the determination date"
      (atom "unmarried_individual" [v "P"])
      [atom "person" [v "P"]]
      [atom "settled_married_to_someone" [v "P"]],
    r "§7703(b) not considered married (living apart)"
      (atom "unmarried_individual" [v "P"])
      [atom "living_apart_unmarried" [v "P"]],
    r "§2(b)(1), (2)(A) not married at the close of the taxable year"
      (atom "not_married_for_head_of_household" [v "P"])
      [atom "unmarried_individual" [v "P"]],
    r "§2(b)(2)(B) considered not married when the spouse is a nonresident alien"
      (atom "not_married_for_head_of_household" [v "P"])
      [atom "married" [v "P", v "S"], atom "nonresident_alien" [v "S"]],
    r "§2(b)(1)(A)(i)(I)-(II) a child married at the close of the year who made a joint return does not count"
      (atom "child_excluded_for_head_of_household" [v "C"])
      [atom "married_individual" [v "C"], atom "joint_return_filed" [v "C"]],
    r "§2(a) surviving spouse: spouse died in the last two years, a household for a dependent child, no remarriage, joint return possible"
      (atom "surviving_spouse" [v "T"])
      [atom "spouse_died_in_preceding_two_years" [v "T", v "S"],
       atom "joint_return_could_have_been_made" [v "T", v "S"],
       atom "maintains_home_all_year_for" [v "T", v "C"], atom "dependent" [v "C", v "T"],
       atom "son_or_daughter" [v "C", v "T"]]
      [atom "remarried_before_close" [v "T"]]
  ]
  freeze := [("surviving_spouse", "settled_surviving_spouse"),
             ("child_excluded_for_head_of_household", "settled_child_excluded_for_head_of_household")]
}

/-! ## 5. Head of household, joint return -/

def stage5 : Stage := {
  rules := [
    r "§2(b)(1)(A)(i) head of household: a home for a qualifying child"
      (atom "head_of_household" [v "T"])
      [atom "taxpayer" [v "T"], atom "not_married_for_head_of_household" [v "T"],
       atom "maintains_home_over_half_year_for" [v "T", v "C"], atom "qualifying_child" [v "C", v "T"]]
      [atom "settled_surviving_spouse" [v "T"], atom "nonresident_alien" [v "T"],
       atom "settled_child_excluded_for_head_of_household" [v "C"]],
    r "§2(b)(1)(A)(ii) head of household: a home for another dependent (§2(b)(3)(B))"
      (atom "head_of_household" [v "T"])
      [atom "taxpayer" [v "T"], atom "not_married_for_head_of_household" [v "T"],
       atom "maintains_home_over_half_year_for" [v "T", v "D"],
       atom "dependent_not_only_by_household" [v "D", v "T"]]
      [atom "settled_surviving_spouse" [v "T"], atom "nonresident_alien" [v "T"]],
    r "§2(b)(1)(B) head of household: a household for a dependent father or mother"
      (atom "head_of_household" [v "T"])
      [atom "taxpayer" [v "T"], atom "not_married_for_head_of_household" [v "T"],
       atom "maintains_household_all_year_for" [v "T", v "F"], atom "rel" [v "F", c "parent", v "T"],
       atom "dependent_not_only_by_household" [v "F", v "T"]]
      [atom "settled_surviving_spouse" [v "T"], atom "nonresident_alien" [v "T"]],
    r "§1(a)(1), §2(a)(2)(B) a married individual who makes a single return jointly (no nonresident alien spouse)"
      (atom "files_joint" [v "T"])
      [atom "married" [v "T", v "S"], atom "elects_joint_return" [v "T"]]
      [atom "nonresident_alien" [v "T"], atom "nonresident_alien" [v "S"]]
  ]
  freeze := [("head_of_household", "settled_head_of_household"),
             ("files_joint", "settled_files_joint")]
}

/-! ## 6. Filing status (§1) -/

def stage6 : Stage := {
  rules := [
    r "§1(a)(1) married individual filing a joint return"
      (atom "filing_status" [v "T", c "joint"])
      [atom "files_joint" [v "T"], atom "individual" [v "T"]],
    r "§1(a)(2) surviving spouse"
      (atom "filing_status" [v "T", c "surviving_spouse"])
      [atom "surviving_spouse" [v "T"], atom "individual" [v "T"]],
    r "§1(b) head of household"
      (atom "filing_status" [v "T", c "head_of_household"])
      [atom "head_of_household" [v "T"], atom "individual" [v "T"]],
    r "§1(c) unmarried individual (not a surviving spouse or head of household)"
      (atom "filing_status" [v "T", c "unmarried"])
      [atom "unmarried_individual" [v "T"], atom "individual" [v "T"]]
      [atom "settled_surviving_spouse" [v "T"], atom "settled_head_of_household" [v "T"]],
    r "§1(d) married individual filing a separate return"
      (atom "filing_status" [v "T", c "married_separate"])
      [atom "married_individual" [v "T"], atom "individual" [v "T"]]
      [atom "settled_files_joint" [v "T"], atom "settled_head_of_household" [v "T"]]
  ]
}

/-! ## 7. Deductions and exemptions -/

def stage7 : Stage := {
  rules := [
    r "§63(a), (b) an individual who does not elect to itemize takes the standard deduction"
      (atom "takes_standard_deduction" [v "T"])
      [atom "individual" [v "T"]]
      [atom "elects_to_itemize" [v "T"]],
    r "§63(c)(6)(A) married filing separately where the taxpayer itemizes: standard deduction is zero"
      (atom "standard_deduction_zero" [v "T"])
      [atom "filing_status" [v "T", c "married_separate"], atom "elects_to_itemize" [v "T"]],
    r "§63(c)(6)(A) married filing separately where the spouse itemizes: standard deduction is zero"
      (atom "standard_deduction_zero" [v "T"])
      [atom "filing_status" [v "T", c "married_separate"], atom "spouse_itemizes" [v "T"]],
    r "§63(c)(6)(B) nonresident alien: standard deduction is zero"
      (atom "standard_deduction_zero" [v "T"])
      [atom "takes_standard_deduction" [v "T"], atom "nonresident_alien" [v "T"]],
    r "§63(c)(2)(A)(i) basic standard deduction: joint return"
      (atom "basic_standard_deduction" [v "T", c "joint_or_surviving_spouse"])
      [atom "filing_status" [v "T", c "joint"]],
    r "§63(c)(2)(A)(ii) basic standard deduction: surviving spouse"
      (atom "basic_standard_deduction" [v "T", c "joint_or_surviving_spouse"])
      [atom "filing_status" [v "T", c "surviving_spouse"]],
    r "§63(c)(2)(B) basic standard deduction: head of household"
      (atom "basic_standard_deduction" [v "T", c "head_of_household"])
      [atom "filing_status" [v "T", c "head_of_household"]],
    r "§63(c)(2)(C) basic standard deduction: any other case (unmarried)"
      (atom "basic_standard_deduction" [v "T", c "other"])
      [atom "filing_status" [v "T", c "unmarried"]],
    r "§63(c)(2)(C) basic standard deduction: any other case (married filing separately)"
      (atom "basic_standard_deduction" [v "T", c "other"])
      [atom "filing_status" [v "T", c "married_separate"]],
    r "§63(c)(5) basic standard deduction of an individual who is another taxpayer's dependent is limited"
      (atom "basic_deduction_limited" [v "T"])
      [atom "taxpayer" [v "T"], atom "is_dependent_of_another" [v "T"]],
    r "§63(c)(7) taxable year 2018 through 2025: the substituted dollar amounts apply"
      (atom "special_dollar_amounts" [v "T"])
      [atom "taxable_year_2018_through_2025" [v "T"]],
    r "§63(f)(1)(A) additional amount: the taxpayer is 65 or older"
      (atom "additional_amount" [v "T", c "taxpayer_aged"])
      [atom "taxpayer" [v "T"], atom "aged" [v "T"]],
    r "§63(f)(2)(A) additional amount: the taxpayer is blind"
      (atom "additional_amount" [v "T", c "taxpayer_blind"])
      [atom "taxpayer" [v "T"], atom "blind" [v "T"]],
    r "§63(f)(1)(A) additional amount: on a joint return the spouse is also the taxpayer, aged 65"
      (atom "additional_amount" [v "T", c "joint_spouse_aged"])
      [atom "exemption_for" [v "T", v "S", c "joint_spouse"], atom "aged" [v "S"]],
    r "§63(f)(2)(A) additional amount: on a joint return the spouse is also the taxpayer, blind"
      (atom "additional_amount" [v "T", c "joint_spouse_blind"])
      [atom "exemption_for" [v "T", v "S", c "joint_spouse"], atom "blind" [v "S"]],
    r "§63(f)(1)(B) additional amount: a spouse aged 65 for whom an exemption is allowable under §151(b)"
      (atom "additional_amount" [v "T", c "spouse_aged"])
      [atom "exemption_for" [v "T", v "S", c "spouse"], atom "aged" [v "S"]],
    r "§63(f)(2)(B) additional amount: a blind spouse for whom an exemption is allowable under §151(b)"
      (atom "additional_amount" [v "T", c "spouse_blind"])
      [atom "exemption_for" [v "T", v "S", c "spouse"], atom "blind" [v "S"]],
    r "§63(f)(3) unmarried and not a surviving spouse: the additional amounts are higher"
      (atom "higher_additional_amount" [v "T"])
      [atom "taxpayer" [v "T"], atom "unmarried_individual" [v "T"]]
      [atom "settled_surviving_spouse" [v "T"]],
    r "§151(b) exemption for the taxpayer"
      (atom "exemption_for" [v "T", v "T", c "taxpayer"])
      [atom "taxpayer" [v "T"], atom "individual" [v "T"]],
    r "§151(b) additional exemption for the spouse: separate returns, no gross income, not another's dependent"
      (atom "exemption_for" [v "T", v "S", c "spouse"])
      [atom "married" [v "T", v "S"], atom "married_individual" [v "T"], atom "has_no_income" [v "S"],
       atom "individual" [v "T"]]
      [atom "settled_files_joint" [v "T"], atom "settled_is_dependent_of_another" [v "S"]],
    r "§151(b), §1(a)(1) joint return: each spouse is a taxpayer, so the spouse has the exemption for the taxpayer too"
      (atom "exemption_for" [v "T", v "S", c "joint_spouse"])
      [atom "files_joint" [v "T"], atom "married" [v "T", v "S"], atom "individual" [v "T"]],
    r "§151(c) exemption for each dependent"
      (atom "exemption_for" [v "T", v "D", c "dependent"])
      [atom "dependent" [v "D", v "T"], atom "individual" [v "T"]],
    r "§151(c), §1(a)(1) joint return: an exemption for each dependent of either spouse"
      (atom "exemption_for" [v "T", v "D", c "dependent"])
      [atom "files_joint" [v "T"], atom "married" [v "T", v "S"], atom "dependent" [v "D", v "S"],
       atom "individual" [v "T"]],
    r "§151(d)(2) exemption amount is zero for the taxpayer who is another taxpayer's dependent"
      (atom "exemption_amount_zero" [v "T", v "P"])
      [atom "exemption_for" [v "T", v "P", c "taxpayer"], atom "is_dependent_of_another" [v "P"]],
    r "§151(d)(2) exemption amount is zero for a joint-return spouse who is another taxpayer's dependent"
      (atom "exemption_amount_zero" [v "T", v "P"])
      [atom "exemption_for" [v "T", v "P", c "joint_spouse"], atom "is_dependent_of_another" [v "P"]],
    r "§151(d)(5) taxable year 2018 through 2025: the exemption amount is zero"
      (atom "exemption_amount_zero_year" [v "T"])
      [atom "taxable_year_2018_through_2025" [v "T"]],
    r "§68(f) taxable year 2018 through 2025: the overall limitation on itemized deductions does not apply"
      (atom "itemized_limitation_off" [v "T"])
      [atom "taxable_year_2018_through_2025" [v "T"]]
  ]
}

/-! ## 8. Employment and wages -/

def stage8a : Stage := {
  rules := [
    r "§3306(c)(1)(A)(i) agricultural labor for a person who paid $20,000 or more in cash this year"
      (atom "ag_labor_for_qualifying_person" [v "P"])
      [atom "service_in_year" [v "P", v "Yr"], atom "ag_cash_20000" [v "Yr"]],
    r "§3306(c)(1)(A)(i) agricultural labor for a person who paid $20,000 or more in cash the preceding year"
      (atom "ag_labor_for_qualifying_person" [v "P"])
      [atom "service_in_year" [v "P", v "Yr"], atom "preceding_calendar_year" [v "Yr", v "Q"],
       atom "ag_cash_20000" [v "Q"]],
    r "§3306(c)(1)(A)(ii) agricultural labor for a person who employed 5 or more on 10 days in different weeks this year"
      (atom "ag_labor_for_qualifying_person" [v "P"])
      [atom "service_in_year" [v "P", v "Yr"], atom "ten_weeks_with_5_agricultural_employees" [v "Yr"]],
    r "§3306(c)(1)(A)(ii) agricultural labor for a person who employed 5 or more on 10 days in different weeks the preceding year"
      (atom "ag_labor_for_qualifying_person" [v "P"])
      [atom "service_in_year" [v "P", v "Yr"], atom "preceding_calendar_year" [v "Yr", v "Q"],
       atom "ten_weeks_with_5_agricultural_employees" [v "Q"]],
    r "§3306(c)(2) domestic service for a person who paid $1,000 or more in cash this year"
      (atom "domestic_service_for_qualifying_person" [v "P"])
      [atom "service_in_year" [v "P", v "Yr"], atom "domestic_cash_1000" [v "Yr"]],
    r "§3306(c)(2) domestic service for a person who paid $1,000 or more in cash the preceding year"
      (atom "domestic_service_for_qualifying_person" [v "P"])
      [atom "service_in_year" [v "P", v "Yr"], atom "preceding_calendar_year" [v "Yr", v "Q"],
       atom "domestic_cash_1000" [v "Q"]]
  ]
  freeze := [("ag_labor_for_qualifying_person", "settled_ag_labor_for_qualifying_person"),
             ("domestic_service_for_qualifying_person", "settled_domestic_service_for_qualifying_person")]
}

def employerIs (kind : String) : Atom := atom "employer_kind" [c kind]

def excepted (name : String) (body : List Atom) (neg : List Atom := []) : Rule :=
  r name (atom "excepted_from_employment" [v "P"]) body neg

def stage8b : Stage := {
  rules := [
    excepted "§3306(c)(1) agricultural labor is excepted unless performed for a person described in (c)(1)(A)"
      [atom "service_kind" [v "P", c "agricultural"]] [atom "settled_ag_labor_for_qualifying_person" [v "P"]],
    excepted "§3306(c)(1)(B) agricultural labor by an alien admitted under sections 214(c) and 101(a)(15)(H) is excepted"
      [atom "service_kind" [v "P", c "agricultural"], atom "status_during_service" [v "P", c "h2a_alien"]],
    excepted "§3306(c)(2) domestic service is excepted unless performed for a person who paid $1,000 or more in cash"
      [atom "service_kind" [v "P", c "domestic"]] [atom "settled_domestic_service_for_qualifying_person" [v "P"]],
    excepted "§3306(c)(5)(A) service by the employer's parent (in the employ of his son or daughter)"
      [atom "employee_is_parent_of_employer" [v "P"]],
    excepted "§3306(c)(5)(A) service by the employer's spouse"
      [atom "employee_is_spouse_of_employer" [v "P"]],
    excepted "§3306(c)(5)(B) service by a child under 21 in the employ of his father or mother"
      [atom "employee_is_child_under_21_of_employer" [v "P"]],
    excepted "§3306(c)(6) service in the employ of the United States Government"
      [atom "payment" [v "P"], employerIs "us_government"],
    excepted "§3306(c)(7) service in the employ of a State or political subdivision"
      [atom "payment" [v "P"], employerIs "state"],
    excepted "§3306(c)(10)(A)(i) service by a student enrolled and regularly attending classes, in the employ of the school"
      [atom "status_during_service" [v "P", c "student_of_employer"], employerIs "school"],
    excepted "§3306(c)(10)(A)(ii) service by the spouse of such a student, in the employ of the school"
      [atom "status_during_service" [v "P", c "spouse_of_student_of_employer"], employerIs "school"],
    excepted "§3306(c)(10)(B) service by a patient, in the employ of the hospital"
      [atom "status_during_service" [v "P", c "patient_of_employer"], employerIs "hospital"],
    excepted "§3306(c)(11) service in the employ of a foreign government"
      [atom "payment" [v "P"], employerIs "foreign_government"],
    excepted "§3306(c)(13) service by a student nurse in the employ of a hospital"
      [atom "status_during_service" [v "P", c "student_nurse"], employerIs "hospital"],
    excepted "§3306(c)(13) service by a student nurse in the employ of a nurses' training school"
      [atom "status_during_service" [v "P", c "student_nurse"], employerIs "nurses_training_school"],
    excepted "§3306(c)(16) service in the employ of an international organization"
      [atom "payment" [v "P"], employerIs "international_organization"],
    excepted "§3306(c)(21) service performed by a person committed to a penal institution"
      [atom "status_during_service" [v "P", c "committed_to_penal_institution"]]
  ]
  freeze := [("excepted_from_employment", "settled_excepted_from_employment")]
}

def stage8c : Stage := {
  rules := [
    r "§3306(c)(A) service within the United States by an employee for the person employing him"
      (atom "in_employment" [v "P"])
      [atom "performed_in_united_states" [v "P"]]
      [atom "settled_excepted_from_employment" [v "P"]],
    r "§3306(c)(B) service outside the United States by a citizen as an employee of an American employer"
      (atom "in_employment" [v "P"])
      [atom "performed_outside_united_states" [v "P"], atom "employee_is_us_citizen" [v "P"],
       atom "employer_is_american"]
      [atom "performed_in_contiguous_country_with_agreement" [v "P"],
       atom "settled_excepted_from_employment" [v "P"]],
    r "§3306(b)(2)(A) payment under a plan on account of sickness or accident disability is not wages"
      (atom "wage_exclusion" [v "P", c "§3306(b)(2)(A)"])
      [atom "payment_of_kind" [v "P", c "sickness_accident_plan"], atom "paid_under_employer_plan" [v "P"]],
    r "§3306(b)(2)(C) payment under a plan on account of death is not wages"
      (atom "wage_exclusion" [v "P", c "§3306(b)(2)(C)"])
      [atom "payment_of_kind" [v "P", c "death_plan"], atom "paid_under_employer_plan" [v "P"]],
    r "§3306(b)(7) remuneration not in cash for service not in the course of the employer's trade or business is not wages"
      (atom "wage_exclusion" [v "P", c "§3306(b)(7)"])
      [atom "paid_in_other_medium" [v "P"], atom "remuneration_not_in_course_of_business" [v "P"]],
    r "§3306(b)(10) payment under a plan on termination because of death or disability retirement is not wages"
      (atom "wage_exclusion" [v "P", c "§3306(b)(10)"])
      [atom "payment_of_kind" [v "P", c "termination_plan"], atom "paid_under_employer_plan" [v "P"],
       atom "terminated_by_death_or_disability_retirement" [v "P"]]
      [atom "would_have_been_paid_anyway" [v "P"]],
    r "§3306(b)(11) remuneration for agricultural labor not paid in cash is not wages"
      (atom "wage_exclusion" [v "P", c "§3306(b)(11)"])
      [atom "service_kind" [v "P", c "agricultural"], atom "paid_in_other_medium" [v "P"]],
    r "§3306(b)(15) payment to a survivor or estate after the calendar year of the employee's death is not wages"
      (atom "wage_exclusion" [v "P", c "§3306(b)(15)"])
      [atom "paid_to_survivor_or_estate_after_year_of_death" [v "P"]],
    r "§3306(b) a remuneration that one of paragraphs (2), (7), (10), (11), (15) excludes"
      (atom "excluded_from_wages" [v "P"])
      [atom "wage_exclusion" [v "P", v "Para"]]
  ]
  freeze := [("excluded_from_wages", "settled_excluded_from_wages")]
}

def stage8d : Stage := {
  rules := [
    r "§3306(b) wages: remuneration for employment, except what paragraphs (2), (7), (10), (11), (15) exclude (the $7,000 limit of (b)(1) is applied to the total)"
      (atom "wage_remuneration" [v "P"])
      [atom "in_employment" [v "P"]]
      [atom "settled_excluded_from_wages" [v "P"]]
  ]
  -- the encoder adds `wages_1500`, `ag_wages_20000`, `domestic_cash_wages_1000` (they add up the
  -- wages after the $7,000 limit): see `Law.wageThresholdFacts`.
  tag := "wages"
}

/-! ## 9. Employer, tax on wages -/

def stage9 : Stage := {
  rules := [
    r "§3306(a)(1)(A) paid wages of $1,500 or more during the calendar year"
      (atom "employer_general" [v "T"])
      [atom "taxpayer" [v "T"], atom "calendar_year" [v "Yr"], atom "wages_1500" [v "Yr"]],
    r "§3306(a)(1)(A) paid wages of $1,500 or more during the preceding calendar year"
      (atom "employer_general" [v "T"])
      [atom "taxpayer" [v "T"], atom "calendar_year" [v "Yr"], atom "preceding_calendar_year" [v "Yr", v "Q"],
       atom "wages_1500" [v "Q"]],
    r "§3306(a)(1)(B) employed someone on 10 days in different weeks during the calendar year"
      (atom "employer_general" [v "T"])
      [atom "taxpayer" [v "T"], atom "calendar_year" [v "Yr"], atom "ten_weeks_with_an_employee" [v "Yr"]],
    r "§3306(a)(1)(B) employed someone on 10 days in different weeks during the preceding calendar year"
      (atom "employer_general" [v "T"])
      [atom "taxpayer" [v "T"], atom "calendar_year" [v "Yr"], atom "preceding_calendar_year" [v "Yr", v "Q"],
       atom "ten_weeks_with_an_employee" [v "Q"]],
    r "§3306(a)(2)(A) paid wages of $20,000 or more for agricultural labor during the calendar year"
      (atom "employer_agricultural" [v "T"])
      [atom "taxpayer" [v "T"], atom "calendar_year" [v "Yr"], atom "ag_wages_20000" [v "Yr"]],
    r "§3306(a)(2)(A) paid wages of $20,000 or more for agricultural labor during the preceding calendar year"
      (atom "employer_agricultural" [v "T"])
      [atom "taxpayer" [v "T"], atom "calendar_year" [v "Yr"], atom "preceding_calendar_year" [v "Yr", v "Q"],
       atom "ag_wages_20000" [v "Q"]],
    r "§3306(a)(2)(B) employed 5 or more in agricultural labor on 10 days in different weeks during the calendar year"
      (atom "employer_agricultural" [v "T"])
      [atom "taxpayer" [v "T"], atom "calendar_year" [v "Yr"],
       atom "ten_weeks_with_5_agricultural_employees" [v "Yr"]],
    r "§3306(a)(2)(B) employed 5 or more in agricultural labor on 10 days in different weeks during the preceding calendar year"
      (atom "employer_agricultural" [v "T"])
      [atom "taxpayer" [v "T"], atom "calendar_year" [v "Yr"], atom "preceding_calendar_year" [v "Yr", v "Q"],
       atom "ten_weeks_with_5_agricultural_employees" [v "Q"]],
    r "§3306(a)(3) paid cash wages of $1,000 or more for domestic service during the calendar year"
      (atom "employer_domestic" [v "T"])
      [atom "taxpayer" [v "T"], atom "calendar_year" [v "Yr"], atom "domestic_cash_wages_1000" [v "Yr"]],
    r "§3306(a)(3) paid cash wages of $1,000 or more for domestic service during the preceding calendar year"
      (atom "employer_domestic" [v "T"])
      [atom "taxpayer" [v "T"], atom "calendar_year" [v "Yr"], atom "preceding_calendar_year" [v "Yr", v "Q"],
       atom "domestic_cash_wages_1000" [v "Q"]],
    r "§3301, §3306(a)(1) an employer in general"
      (atom "employer" [v "T"]) [atom "employer_general" [v "T"]],
    r "§3301, §3306(a)(2) an employer of agricultural labor"
      (atom "employer" [v "T"]) [atom "employer_agricultural" [v "T"]],
    r "§3301, §3306(a)(3) an employer of domestic service"
      (atom "employer" [v "T"]) [atom "employer_domestic" [v "T"]],
    r "§3306(a)(1), (4) a paragraph (1) employer pays the tax on wages for other service"
      (atom "wages_taxed" [v "T", c "general"]) [atom "employer_general" [v "T"]],
    r "§3306(a)(1), (4) a paragraph (1) employer pays the tax on agricultural wages"
      (atom "wages_taxed" [v "T", c "agricultural"]) [atom "employer_general" [v "T"]],
    r "§3306(a)(2), (4) an agricultural employer pays the tax on agricultural wages"
      (atom "wages_taxed" [v "T", c "agricultural"]) [atom "employer_agricultural" [v "T"]],
    r "§3306(a)(3) a domestic employer pays the tax on domestic wages"
      (atom "wages_taxed" [v "T", c "domestic"]) [atom "employer_domestic" [v "T"]],
    r "§3306(a)(4) a paragraph (1) employer also pays the tax on domestic wages"
      (atom "wages_taxed" [v "T", c "domestic"]) [atom "employer_general" [v "T"]],
    r "§3306(a)(4) an agricultural employer also pays the tax on domestic wages"
      (atom "wages_taxed" [v "T", c "domestic"]) [atom "employer_agricultural" [v "T"]]
  ]
}

def stages : List Stage :=
  [stage1, stage2, stage3, stage4, stage5, stage6, stage7, stage8a, stage8b, stage8c, stage8d, stage9]

def allRules : List Rule := stages.flatMap (·.rules)

end Law
