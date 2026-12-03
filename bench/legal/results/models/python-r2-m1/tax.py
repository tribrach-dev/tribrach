#!/usr/bin/env python3
"""Tax model of the statutes in statute.md (§3301, §3306, §1, §63, §2, §7703,
§151, §152, §68).

Usage:  python3 tax.py case.json
Prints one trace line per step ("[§...] ...") and ends with "= <whole dollars>".
See INPUT.md for the input format.
"""
import json
import re
import sys
from datetime import date, timedelta
from decimal import Decimal as D, ROUND_HALF_UP, ROUND_CEILING

INF = None


# --------------------------------------------------------------------------
# helpers
# --------------------------------------------------------------------------
def say(sec, msg):
    print(f"[{sec}] {msg}")


def warn(msg):
    print(f"WARNING: {msg}", file=sys.stderr)
    print(f"[warning] {msg}")


def money(x, default=0):
    if x is None:
        return D(default)
    if isinstance(x, str):
        x = x.replace("$", "").replace(",", "").strip()
    return D(str(x))


def fm(x):
    """format a Decimal as dollars"""
    x = D(x)
    s = f"{x:,.2f}"
    if s.endswith(".00"):
        s = s[:-3]
    return "$" + s


MONTHS = {m: i + 1 for i, m in enumerate(
    ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"])}


def pdate(s):
    """Parse a date. ISO 'YYYY-MM-DD', 'Feb 3rd, 1992', 'February 3, 1992',
    '3 February 1992'. A bare year 'YYYY' (or integer) means July 1 of that year."""
    if s is None or s == "":
        return None
    if isinstance(s, date):
        return s
    if isinstance(s, int):
        return date(s, 7, 1)
    t = str(s).strip()
    m = re.fullmatch(r"(\d{4})-(\d{1,2})-(\d{1,2})", t)
    if m:
        return date(int(m[1]), int(m[2]), int(m[3]))
    m = re.fullmatch(r"(\d{1,2})/(\d{1,2})/(\d{4})", t)
    if m:
        return date(int(m[3]), int(m[1]), int(m[2]))
    m = re.fullmatch(r"(\d{4})", t)
    if m:
        return date(int(m[1]), 7, 1)
    t2 = re.sub(r"(\d)(st|nd|rd|th)\b", r"\1", t.lower()).replace(",", " ")
    toks = t2.split()
    mon = day = yr = None
    for tk in toks:
        if tk[:3] in MONTHS and tk.isalpha():
            mon = MONTHS[tk[:3]]
        elif tk.isdigit() and len(tk) == 4:
            yr = int(tk)
        elif tk.isdigit():
            day = int(tk)
    if mon and day and yr:
        return date(yr, mon, day)
    raise ValueError(f"cannot parse date {s!r}")


def age_on(birth, on):
    return on.year - birth.year - ((on.month, on.day) < (birth.month, birth.day))


def truthy(x):
    return bool(x) and x not in ("false", "False", "no", "0")


def check_keys(obj, allowed, where):
    if not isinstance(obj, dict):
        raise ValueError(f"{where} must be a JSON object")
    for k in obj:
        if k not in allowed:
            warn(f"unknown field '{k}' in {where} (ignored)")


def nra(val, year):
    """nonresident alien at any time during `year`.  true = in every year;
    list = those calendar years."""
    if isinstance(val, list):
        return year in [int(v) for v in val]
    return truthy(val)


# --------------------------------------------------------------------------
# relationships
# --------------------------------------------------------------------------
REL = {}


def _reg(tok, names):
    for n in names.split():
        REL[n] = tok


_reg("CHILD", "son daughter child adopted_son adopted_daughter adopted_child")
_reg("STEPCHILD", "stepson stepdaughter stepchild")
_reg("DESC_CHILD", "grandson granddaughter grandchild great_grandchild great_grandson "
                   "great_granddaughter descendant_of_child descendant")
_reg("SIBLING", "brother sister sibling half_brother half_sister")
_reg("STEPSIBLING", "stepbrother stepsister stepsibling")
_reg("NIBLING", "nephew niece")  # child of a brother or sister
_reg("STEPNIBLING", "stepnephew stepniece child_of_stepsibling")
_reg("DESC_SIB", "grandnephew grandniece descendant_of_sibling")
_reg("PARENT", "father mother parent")
_reg("ANCESTOR", "grandfather grandmother grandparent ancestor great_grandparent")
_reg("STEPPARENT", "stepfather stepmother stepparent")
_reg("PIBLING", "uncle aunt")  # brother/sister of father or mother
_reg("INLAW", "son_in_law daughter_in_law father_in_law mother_in_law "
              "brother_in_law sister_in_law")
_reg("OTHER", "other household_member friend unrelated")


def reltok(s):
    k = str(s).strip().lower().replace("-", "_").replace(" ", "_")
    if k in REL:
        return REL[k]
    warn(f"unknown relationship '{s}'; treated as 'other' (qualifies only as a household member)")
    return "OTHER"


# --------------------------------------------------------------------------
# rate tables (§1)  rows: (lower bound, base tax, rate)
# --------------------------------------------------------------------------
TABLES = {
    "1(a)": [(0, D(0), D("0.15")), (36900, D(5535), D("0.28")), (89150, D(20165), D("0.31")),
             (140000, D("35928.50"), D("0.36")), (250000, D("75528.50"), D("0.396"))],
    "1(b)": [(0, D(0), D("0.15")), (29600, D(4440), D("0.28")), (76400, D(17544), D("0.31")),
             (127500, D(33385), D("0.36")), (250000, D(77485), D("0.396"))],
    "1(c)": [(0, D(0), D("0.15")), (22100, D(3315), D("0.28")), (53500, D(12107), D("0.31")),
             (115000, D(31172), D("0.36")), (250000, D(79772), D("0.396"))],
    "1(d)": [(0, D(0), D("0.15")), (18450, D("2767.50"), D("0.28")), (44575, D("10082.50"), D("0.31")),
             (70000, D("17964.25"), D("0.36")), (125000, D("37764.25"), D("0.396"))],
}
ROMAN = ["i", "ii", "iii", "iv", "v"]


def bracket_tax(sec, ti):
    rows = TABLES[sec]
    idx = 0
    for i, (lo, _, _) in enumerate(rows):
        if ti > lo:
            idx = i
    lo, base, rate = rows[idx]
    tax = base + rate * (ti - lo)
    if idx == 0:
        say(f"§{sec}({ROMAN[idx]})", f"taxable income {fm(ti)} is not over {fm(rows[1][0])}: "
                                    f"{rate*100:g}% x {fm(ti)} = {fm(tax)}")
    else:
        say(f"§{sec}({ROMAN[idx]})", f"taxable income {fm(ti)} is over {fm(lo)}: {fm(base)} + "
                                    f"{rate*100:g}% x ({fm(ti)} - {fm(lo)}) = {fm(tax)}")
    return tax


# --------------------------------------------------------------------------
# PART A: employer excise tax  (§3301, §3306)
# --------------------------------------------------------------------------
EMP_KEYS = {"name", "count", "category", "location", "us_citizen", "is_employee",
            "relationship_to_employer", "birth_date", "death_date", "h2a_alien",
            "student_of_employer_school", "spouse_of_student_of_employer_school",
            "patient_of_employer_hospital", "student_nurse", "committed_periods",
            "payments", "notes", "employer_type", "relationship_start_date", "relationship_end_date"}
PAY_KEYS = {"year", "amount", "medium", "kind", "date", "while_committed",
            "not_in_course_of_trade_or_business", "under_plan_for_employees",
            "would_have_been_paid_anyway", "service_from", "service_to", "notes"}
KINDS = {"remuneration", "sickness_accident_disability", "death_benefit",
         "termination_death_or_disability_retirement", "to_survivor_or_estate"}
EMPLOYER_TYPES = {"private", "us_government", "state_or_political_subdivision",
                  "foreign_government", "international_organization",
                  "school_college_university", "hospital", "nurses_training_school"}
CATS = {"general", "agricultural", "domestic"}


class Employer:
    def __init__(self, case, Y):
        self.Y = Y
        e = case.get("employer") or {}
        check_keys(e, {"type", "american", "employment_days", "notes"}, "employer")
        self.type = e.get("type", "private")
        if self.type not in EMPLOYER_TYPES:
            warn(f"unknown employer type '{self.type}'")
        self.american = e.get("american", True)
        self.days = e.get("employment_days") or {}
        self.emps = []
        for i, em in enumerate(case.get("employees") or []):
            check_keys(em, EMP_KEYS, f"employees[{i}]")
            em = dict(em)
            em.setdefault("category", "general")
            if em["category"] not in CATS:
                warn(f"employees[{i}] unknown category '{em['category']}', using 'general'")
                em["category"] = "general"
            em["count"] = int(em.get("count", 1))
            pays = []
            for j, p in enumerate(em.get("payments") or []):
                check_keys(p, PAY_KEYS, f"employees[{i}].payments[{j}]")
                p = dict(p)
                p["amount"] = money(p.get("amount"))
                p["year"] = int(p["year"])
                p["medium"] = p.get("medium", "cash")
                p["kind"] = p.get("kind", "remuneration")
                if p["kind"] not in KINDS:
                    warn(f"unknown payment kind '{p['kind']}', treated as 'remuneration'")
                    p["kind"] = "remuneration"
                pays.extend(self.split_by_relationship(em, p))
            em["payments"] = pays
            em["_label"] = em.get("name") or f"employees[{i}]"
            self.emps.append(em)

    @staticmethod
    def split_by_relationship(em, p):
        """§3306(c)(5): the spouse/parent/child exception covers service performed in the employ of the
        spouse etc.  If the relationship started/ended during the period of service (service_from/service_to on
        the payment, relationship_start_date/relationship_end_date on the employee), only the part of the
        service (pro rata by days) performed while the relationship existed is excepted."""
        rs, re_ = pdate(em.get("relationship_start_date")), pdate(em.get("relationship_end_date"))
        sf, st = pdate(p.get("service_from")), pdate(p.get("service_to"))
        rel = str(em.get("relationship_to_employer", "")).lower()
        if not rel or (rs is None and re_ is None) or sf is None or st is None or st < sf:
            return [p]
        lo = max(sf, rs) if rs else sf
        hi = min(st, re_) if re_ else st
        total = (st - sf).days + 1
        inside = max(0, (hi - lo).days + 1)
        if inside >= total:
            return [p]
        a, b = dict(p), dict(p)
        b["_norel"] = True
        a["amount"] = p["amount"] * inside / total
        b["amount"] = p["amount"] - a["amount"]
        if inside == 0:
            return [b]
        return [a, b]

    # ---- raw remuneration tests used inside "employment" -------------------
    def raw_cash(self, cat, y):
        t = D(0)
        for em in self.emps:
            if em["category"] != cat:
                continue
            for p in em["payments"]:
                if p["year"] == y and p["medium"] == "cash" and p["kind"] == "remuneration":
                    t += p["amount"] * em["count"]
        return t

    def day_count(self, y, key):
        d = self.days.get(str(y)) or self.days.get(y) or {}
        if key == "agri_in_employment" and "agri_days_5_or_more_in_employment" not in d:
            key2 = "agri_days_5_or_more"
        else:
            key2 = {"general": "days_with_1_or_more", "agri": "agri_days_5_or_more",
                    "agri_in_employment": "agri_days_5_or_more_in_employment"}[key]
        return int(d.get(key2, 0))

    def agri_covered(self, y, say_it=False):
        """§3306(c)(1)(A): agricultural labor is employment only if the employer paid >= $20,000
        cash remuneration to agricultural workers in y or y-1, or on 10 days (different weeks)
        employed 5 or more in agricultural labor."""
        c = max(self.raw_cash("agricultural", y), self.raw_cash("agricultural", y - 1))
        dd = max(self.day_count(y, "agri"), self.day_count(y - 1, "agri"))
        return c >= 20000 or dd >= 10, c, dd

    def dom_covered(self, y):
        c = max(self.raw_cash("domestic", y), self.raw_cash("domestic", y - 1))
        return c >= 1000, c

    # ---- is the service in a payment 'employment'? (§3306(c)) ----------------
    def employment(self, em, p):
        y = p["year"]
        cat = em["category"]
        if em.get("is_employee", True) is False:
            return False, "not performed by an employee (§3306(c))"
        loc = em.get("location", "united_states")
        if loc == "outside_us":
            if not (truthy(em.get("us_citizen", False)) and self.american):
                return False, "§3306(c)(B): service outside the US requires a US citizen employee of an American employer"
        elif loc == "contiguous_country_with_agreement":
            return False, "§3306(c)(B): service in a contiguous country with an unemployment-compensation agreement is excepted"
        elif loc not in ("united_states", "us"):
            warn(f"unknown location '{loc}', treated as united_states")
        if cat == "agricultural":
            ok, c, dd = self.agri_covered(y)
            if not ok:
                return False, (f"§3306(c)(1)(A): agricultural labor, employer's cash agricultural remuneration "
                               f"{fm(c)} < $20,000 and fewer than 10 qualifying days")
            if truthy(em.get("h2a_alien")):
                return False, "§3306(c)(1)(B): agricultural labor by an H-2A alien"
        if cat == "domestic":
            ok, c = self.dom_covered(y)
            if not ok:
                return False, f"§3306(c)(2): domestic service, cash remuneration {fm(c)} < $1,000"
        rel = "" if p.get("_norel") else str(em.get("relationship_to_employer", "")).lower()
        if rel in ("spouse", "wife", "husband"):
            return False, "§3306(c)(5)(A): service in the employ of his spouse"
        if rel in ("parent", "father", "mother"):
            return False, "§3306(c)(5)(A): service in the employ of his son or daughter"
        if rel in ("child", "son", "daughter"):
            bd = pdate(em.get("birth_date"))
            when = pdate(p.get("date")) or date(y, 12, 31)
            if bd is None:
                warn(f"{em['_label']}: child of employer without birth_date; assumed age 21 or over")
            elif age_on(bd, when) < 21:
                return False, "§3306(c)(5)(B): child under 21 in the employ of his father or mother"
        et = em.get("employer_type", self.type)
        why = {"us_government": "§3306(c)(6): service in the employ of the United States Government",
               "state_or_political_subdivision": "§3306(c)(7): service in the employ of a State or political subdivision",
               "foreign_government": "§3306(c)(11): service in the employ of a foreign government",
               "international_organization": "§3306(c)(16): service in the employ of an international organization"}
        if et in why:
            return False, why[et]
        if et == "school_college_university":
            if truthy(em.get("student_of_employer_school")):
                return False, "§3306(c)(10)(A)(i): service by a student enrolled and regularly attending classes"
            if truthy(em.get("spouse_of_student_of_employer_school")):
                return False, "§3306(c)(10)(A)(ii): service by the spouse of such a student"
        if et == "hospital" and truthy(em.get("patient_of_employer_hospital")):
            return False, "§3306(c)(10)(B): service by a patient of the hospital"
        if et in ("hospital", "nurses_training_school") and truthy(em.get("student_nurse")):
            return False, "§3306(c)(13): service as a student nurse"
        committed = p.get("while_committed")
        if committed is None:
            dt = pdate(p.get("date"))
            committed = False
            if dt:
                for per in em.get("committed_periods") or []:
                    a, b = pdate(per.get("from")), pdate(per.get("to"))
                    if (a is None or a <= dt) and (b is None or dt <= b):
                        committed = True
        if truthy(committed):
            return False, "§3306(c)(21): service performed by a person committed to a penal institution"
        return True, "employment"

    # ---- wages (§3306(b)) --------------------------------------------------
    def wage_pool(self, em, p):
        """returns 'excluded reason' or None if the payment counts toward the $7,000 pool"""
        k = p["kind"]
        if k == "sickness_accident_disability" and truthy(p.get("under_plan_for_employees", True)):
            return "§3306(b)(2)(A): plan payment on account of sickness or accident disability"
        if k == "death_benefit" and truthy(p.get("under_plan_for_employees", True)):
            return "§3306(b)(2)(C): plan payment on account of death"
        if k == "termination_death_or_disability_retirement" \
                and truthy(p.get("under_plan_for_employees", True)) \
                and not truthy(p.get("would_have_been_paid_anyway", False)):
            return "§3306(b)(10): payment on termination because of death or retirement for disability"
        if k == "to_survivor_or_estate":
            dd = pdate(em.get("death_date"))
            if dd is not None and p["year"] > dd.year:
                return "§3306(b)(15): payment to survivor/estate after the year the employee died"
        if p["medium"] != "cash" and truthy(p.get("not_in_course_of_trade_or_business", False)):
            return "§3306(b)(7): non-cash remuneration for service not in the course of the trade or business"
        if p["medium"] != "cash" and em["category"] == "agricultural":
            return "§3306(b)(11): non-cash remuneration for agricultural labor"
        return None

    def wages(self, cat, y, cash_only=False, verbose=False):
        total = D(0)
        for em in self.emps:
            if em["category"] != cat:
                continue
            pool = D(0)
            for p in em["payments"]:
                if p["year"] != y:
                    continue
                if cash_only and p["medium"] != "cash":
                    continue
                ok, why = self.employment(em, p)
                if not ok:
                    if verbose:
                        say("§3306(c)", f"{em['_label']}: {fm(p['amount'])} paid in {y} is not wages - {why}")
                    continue
                ex = self.wage_pool(em, p)
                if ex:
                    if verbose:
                        say("§3306(b)", f"{em['_label']}: {fm(p['amount'])} paid in {y} excluded - {ex}")
                    continue
                pool += p["amount"]
            w = min(pool, D(7000))
            if verbose and (pool > 0):
                cap = " (capped at $7,000 per individual, §3306(b)(1))" if pool > 7000 else ""
                say("§3306(b)", f"{em['_label']}: remuneration {fm(pool)}{cap} -> wages {fm(w)} each x {em['count']}")
            total += w * em["count"]
        return total

    # ---- who is an employer (§3306(a)) ---------------------------------------
    def status(self, y):
        res = {}
        # (a)(1)
        w0, w1 = self.wages("general", y), self.wages("general", y - 1)
        d0, d1 = self.day_count(y, "general"), self.day_count(y - 1, "general")
        a1 = (w0 >= 1500 or w1 >= 1500) or (d0 >= 10 or d1 >= 10)
        say("§3306(a)(1)", f"wages (other than domestic/agricultural) paid {y}: {fm(w0)}, {y-1}: {fm(w1)}; "
                           f"10-day test days {d0}/{d1} -> "
                           + ("employer (A)/(B)" if a1 else "not an employer under (1)"))
        # (a)(2)
        aw0, aw1 = self.wages("agricultural", y), self.wages("agricultural", y - 1)
        ad0, ad1 = self.day_count(y, "agri_in_employment"), self.day_count(y - 1, "agri_in_employment")
        a2 = (aw0 >= 20000 or aw1 >= 20000) or (ad0 >= 10 or ad1 >= 10)
        if aw0 or aw1 or ad0 or ad1 or any(e["category"] == "agricultural" for e in self.emps):
            say("§3306(a)(2)", f"agricultural wages {y}: {fm(aw0)}, {y-1}: {fm(aw1)}; 5-person days {ad0}/{ad1} -> "
                               + ("employer" if a2 else "not an employer under (2)"))
        # (a)(3)
        dw0 = self.wages("domestic", y, cash_only=True)
        dw1 = self.wages("domestic", y - 1, cash_only=True)
        a3 = dw0 >= 1000 or dw1 >= 1000
        if dw0 or dw1 or any(e["category"] == "domestic" for e in self.emps):
            say("§3306(a)(3)", f"cash wages for domestic service {y}: {fm(dw0)}, {y-1}: {fm(dw1)} -> "
                               + ("employer" if a3 else "not an employer under (3)"))
        if a3 and not (a1 or a2):
            say("§3306(a)(4)", "employer only under (3): treated as employer only for wages for domestic service")
        return a1, a2, a3

    def tax(self):
        Y = self.Y
        if not self.emps:
            say("§3301", "no employees listed: no excise tax")
            return D(0)
        a1, a2, a3 = self.status(Y)
        tot = D(0)
        for cat, flag, name in (("general", a1, "(a)(1)"), ("agricultural", a2, "(a)(2)"), ("domestic", a3, "(a)(3)")):
            if not any(e["category"] == cat for e in self.emps):
                continue
            w = self.wages(cat, Y, verbose=True)
            if flag:
                tot += w
                say("§3301", f"{cat} service: employer under §3306{name}; wages paid in {Y}: {fm(w)}")
            else:
                say("§3301", f"{cat} service: not an employer under §3306{name}; wages {fm(w)} not taxed")
        t = tot * D("0.06")
        say("§3301", f"excise tax = 6% x total wages {fm(tot)} = {fm(t)}")
        return t


# --------------------------------------------------------------------------
# PART B: income tax (§1, §63, §2, §7703, §151, §152, §68)
# --------------------------------------------------------------------------
TP_KEYS = {"name", "type", "birth_date", "age_at_year_end", "blind", "nonresident_alien",
           "gross_income", "deductions_for_agi", "adjusted_gross_income", "earned_income",
           "is_dependent_of_another", "maintains_household", "deduction",
           "itemized_deductions", "notes"}
SP_KEYS = {"name", "birth_date", "age_at_year_end", "blind", "nonresident_alien", "gross_income",
           "deductions_for_agi", "is_dependent_of_another", "itemizes_deductions", "notes"}
MAR_KEYS = {"spouse", "start_date", "death_date", "divorce_date", "legally_separated",
            "legal_separation_date", "spouse_absent_last_6_months", "notes"}
REL_KEYS = {"name", "relationship", "birth_date", "death_date", "age_at_year_end", "abode",
            "abode_months", "lives_with_taxpayer", "household_maintained_by_taxpayer", "income",
            "filed_joint_return", "married_at_year_end", "qualifying_child_of_another_taxpayer",
            "was_taxpayer_spouse_during_year", "member_of_taxpayer_household",
            "younger_than_taxpayer", "of", "notes"}


class Income:
    def __init__(self, case, Y):
        self.Y = Y
        self.end = date(Y, 12, 31)
        tp = case.get("taxpayer") or {}
        check_keys(tp, TP_KEYS, "taxpayer")
        self.tp = tp
        self.name = tp.get("name", "taxpayer")
        self.marriages = []
        for i, m in enumerate(case.get("marriages") or []):
            check_keys(m, MAR_KEYS, f"marriages[{i}]")
            sp = m.get("spouse") or {}
            check_keys(sp, SP_KEYS, f"marriages[{i}].spouse")
            self.marriages.append(m)
        self.rels = []
        for i, r in enumerate(case.get("relatives") or []):
            check_keys(r, REL_KEYS, f"relatives[{i}]")
            self.rels.append(r)
        self.joint_req = truthy(case.get("files_jointly", False))
        self.joint = False
        self.spouse_person = {}

    # ---- people ----------------------------------------------------------
    def birth(self, p):
        return pdate(p.get("birth_date"))

    def age_end(self, p, death=None):
        """age at the close of the taxable year (or at death if earlier)"""
        end = self.end
        dd = pdate(death) if death else None
        if dd and dd < end:
            end = dd
        b = self.birth(p)
        if b:
            return age_on(b, end)
        if p.get("age_at_year_end") is not None:
            return int(p["age_at_year_end"])
        return None

    # ---- §7703 --------------------------------------------------------------
    def find_spouse(self):
        Y, end = self.Y, self.end

        def st(m): return pdate(m.get("start_date")) or date(1, 1, 1)

        def sep(m, t):
            if truthy(m.get("legally_separated")) and not m.get("legal_separation_date"):
                return True
            d = pdate(m.get("legal_separation_date"))
            return d is not None and d <= t

        def ended(m, t):
            dv, dt = pdate(m.get("divorce_date")), pdate(m.get("death_date"))
            return (dv is not None and dv <= t) or (dt is not None and dt <= t)

        active = [m for m in self.marriages if st(m) <= end and not ended(m, end)]
        if active:
            m = max(active, key=st)
            return m, not sep(m, end), "spouse living at the close of the year", False
        died = []
        for m in self.marriages:
            dt = pdate(m.get("death_date"))
            dv = pdate(m.get("divorce_date"))
            if dt and dt.year == self.Y and st(m) <= dt and not (dv and dv <= dt):
                died.append(m)
        if died:
            m = max(died, key=lambda m: pdate(m["death_date"]))
            return m, not sep(m, pdate(m["death_date"])), "spouse died during the year (determined at death)", True
        return None, False, "no spouse", False

    def run(self):
        Y, tp, end = self.Y, self.tp, self.end
        N = self.name
        if tp.get("type", "individual") != "individual":
            say("§1", f"{N} is a {tp['type']}, not an individual: no tax is imposed by §1; "
                      f"(§63(c)(6)(D): standard deduction would be zero)")
            return D(0)
        spm, legal_married, why, died_in_year = self.find_spouse()
        spouse = (spm.get("spouse") or {}) if spm else {}
        sname = spouse.get("name", "spouse")
        tp_nra = nra(tp.get("nonresident_alien", False), Y)
        sp_nra = nra(spouse.get("nonresident_alien", False), Y) if spm else False

        # §7703(a)
        if spm:
            say("§7703(a)", f"{N}: {why} ({sname}); "
                            + ("legally married" if legal_married else "legally separated under a decree: not considered married (§7703(a)(2))"))
        else:
            say("§7703(a)", f"{N} has no spouse at the close of the year (or at death of a spouse in the year): not married")

        # joint return?
        joint = False
        if self.joint_req:
            if not (spm and legal_married):
                warn("files_jointly is true but taxpayer is not married; ignored")
            elif tp_nra or sp_nra:
                say("§2(a)(2)(B)", "no joint return may be made if either spouse is a nonresident alien: filing separately")
            else:
                joint = True
        self.joint = joint
        self.spouse_person = spouse
        # §7703(b)
        married = legal_married
        if married and not joint and spm and truthy(spm.get("spouse_absent_last_6_months")):
            kids = [r for r in self.rels if str(r.get("of", "taxpayer")).lower() != "spouse" and self.is_dependent(r)[0] and
                    self.is_dependent(r)[1]["tok"] in ("CHILD", "STEPCHILD", "DESC_CHILD") and
                    self.abode(r) in ("more_than_half", "entire_year")]
            if kids and self.furnishes_household(kids[0]):
                married = False
                say("§7703(b)", f"{N} files separately, maintains a household for more than half the year for a child "
                                f"({kids[0].get('name','child')}) who is a dependent under §151, furnishes over half its cost, and the "
                                "spouse was not a member of the household in the last 6 months: not considered married "
                                "(for §1, §63, §68 - provisions that refer to §7703; not for §2(b))")
        if married:
            say("§7703", f"{N} is a married individual" + (" filing a joint return with " + sname if joint else " not filing jointly"))

        # dependents and §152
        deps = self.dependents(tp_nra)
        # §2(a) surviving spouse
        ss = self.surviving_spouse(deps)
        # §2(b) head of household
        hoh = False
        if not ss:
            hoh = self.head_of_household(deps, spm, legal_married, married, died_in_year, sp_nra, tp_nra)

        # status
        if joint or ss:
            status = "1(a)"
            say("§1(a)", f"{N}: " + ("surviving spouse (§1(a)(2))" if ss and not joint else "joint return (§1(a)(1))"))
        elif hoh:
            status = "1(b)"
            say("§1(b)", f"{N} is a head of household")
        elif not married:
            status = "1(c)"
            say("§1(c)", f"{N} is an unmarried individual (not a surviving spouse or head of household)")
        else:
            status = "1(d)"
            say("§1(d)", f"{N} is a married individual not filing a joint return")
        separate_married = married and not joint

        # AGI
        gross = money(tp.get("gross_income"))
        dagi = money(tp.get("deductions_for_agi"))
        if joint:
            gross += money(spouse.get("gross_income"))
            dagi += money(spouse.get("deductions_for_agi"))
        if tp.get("adjusted_gross_income") is not None:
            agi = money(tp["adjusted_gross_income"])
            say("§63(b)", f"adjusted gross income given: {fm(agi)}")
        else:
            agi = gross - dagi
            say("§63(b)", f"gross income {fm(gross)} - deductions for AGI {fm(dagi)} = adjusted gross income {fm(agi)}")

        in_window = 2018 <= Y <= 2025
        # exemption amount §151(d)
        base_ex = D(0) if in_window else D(2000)
        if in_window:
            say("§151(d)(5)", f"taxable year {Y} is in 2018-2025: exemption amount is zero")
        else:
            say("§151(d)(1)", "exemption amount is $2,000")
        # §68(b) applicable amount
        if status == "1(a)":
            appl = D(300000)
            letter = "(A)"
        elif status == "1(b)":
            appl = D(275000)
            letter = "(B)"
        elif status == "1(c)":
            appl = D(250000)
            letter = "(C)"
        else:
            appl = D(150000)
            letter = "(D)"
        exm = base_ex
        if exm > 0 and agi > appl:
            step = D(1250) if separate_married else D(2500)
            units = ((agi - appl) / step).to_integral_value(rounding=ROUND_CEILING)
            pct = min(D(100), units * 2)
            exm = base_ex * (100 - pct) / 100
            say("§151(d)(3)", f"AGI {fm(agi)} exceeds §68(b)(1){letter} amount {fm(appl)} by {fm(agi-appl)}: "
                              f"{units} x 2 = {pct}% reduction; exemption amount {fm(exm)}")
        elif base_ex > 0:
            say("§151(d)(3)", f"AGI {fm(agi)} does not exceed §68(b)(1){letter} amount {fm(appl)}: no phaseout")

        # exemptions §151
        n_ex = 0
        notes = []
        tp_dep = truthy(tp.get("is_dependent_of_another"))
        if tp_dep:
            say("§151(d)(2)", f"{N} is a dependent of another taxpayer: own exemption amount is zero")
        else:
            n_ex += 1
            notes.append(N)
        if joint:
            if truthy(spouse.get("is_dependent_of_another")):
                say("§151(d)(2)", f"{sname} is a dependent of another taxpayer: exemption amount is zero")
            else:
                n_ex += 1
                notes.append(sname)
        elif spm and legal_married:
            if money(spouse.get("gross_income")) == 0 and not truthy(spouse.get("is_dependent_of_another")):
                n_ex += 1
                notes.append(sname + " (spouse, §151(b))")
        spouse_exempt = (not joint) and spm and legal_married and money(spouse.get("gross_income")) == 0 \
            and not truthy(spouse.get("is_dependent_of_another"))
        for d in deps:
            if d["dependent"]:
                n_ex += 1
                notes.append(d["name"] + " (dependent, §151(c))")
        exemptions = exm * n_ex
        say("§151", f"{n_ex} exemption(s) [{', '.join(notes) or 'none'}] x {fm(exm)} = {fm(exemptions)}")

        # deductions
        itemize = str(tp.get("deduction", "standard")).lower() in ("itemized", "itemize", "itemized_deductions")
        sp_itemizes = truthy(spouse.get("itemizes_deductions")) if spm else False
        if itemize:
            item = money(tp.get("itemized_deductions"))
            say("§63(d)", f"{N} itemizes: itemized deductions {fm(item)}")
            if (not in_window) and agi > appl:
                red = min(D("0.03") * (agi - appl), D("0.8") * item)
                say("§68(a)", f"AGI {fm(agi)} exceeds {fm(appl)}: itemized deductions reduced by lesser of 3% of excess "
                              f"{fm(D('0.03')*(agi-appl))} or 80% of deductions {fm(D('0.8')*item)} = {fm(red)}")
                item -= red
            elif in_window:
                say("§68(f)", f"§68 does not apply to {Y}")
            ded = item
            ti = agi - ded - exemptions
            say("§63(a)", f"taxable income = AGI {fm(agi)} - itemized deductions {fm(ded)} - exemptions {fm(exemptions)} = {fm(ti)}")
        else:
            std = self.standard_deduction(Y, in_window, status, joint, ss, married, tp_nra, separate_married,
                                          sp_itemizes, spm, legal_married, spouse, spouse_exempt, deps)
            ti = agi - std - exemptions
            say("§63(b)", f"taxable income = AGI {fm(agi)} - standard deduction {fm(std)} - exemptions {fm(exemptions)} = {fm(ti)}")
        if ti < 0:
            ti = D(0)
            say("§63", "taxable income cannot be below zero: 0")
        return bracket_tax(status, ti)

    # ---- standard deduction §63(c) ----------------------------------------
    def standard_deduction(self, Y, in_window, status, joint, ss, married, tp_nra, separate_married,
                           sp_itemizes, spm, legal_married, spouse, spouse_exempt, deps):
        tp = self.tp
        N = self.name
        if separate_married and sp_itemizes:
            say("§63(c)(6)(A)", "married individual filing separately whose spouse itemizes: standard deduction is zero")
            return D(0)
        if tp_nra:
            say("§63(c)(6)(B)", f"{N} is a nonresident alien: standard deduction is zero")
            return D(0)
        c_amt = D(12000) if in_window else D(3000)
        b_amt = D(18000) if in_window else D(4400)
        if joint or ss:
            basic = 2 * c_amt
            say("§63(c)(2)(A)", f"joint return/surviving spouse: 200% x {fm(c_amt)} = {fm(basic)}")
        elif status == "1(b)":
            basic = b_amt
            say("§63(c)(2)(B)", f"head of household: basic standard deduction {fm(basic)}")
        else:
            basic = c_amt
            say("§63(c)(2)(C)", f"basic standard deduction {fm(basic)}")
        if truthy(tp.get("is_dependent_of_another")):
            earned = money(tp["earned_income"]) if tp.get("earned_income") is not None else money(tp.get("gross_income"))
            cap = max(D(500), D(250) + earned)
            if basic > cap:
                say("§63(c)(5)", f"{N} is a dependent of another taxpayer: basic standard deduction limited to greater of "
                                 f"$500 or $250 + earned income {fm(earned)} = {fm(cap)}")
                basic = cap
        # additional §63(f)
        unmarried = not married
        amt = D(750) if (unmarried and not ss) else D(600)
        if unmarried and not ss:
            say("§63(f)(3)", f"{N} is not married and not a surviving spouse: additional amounts are $750")
        cnt = 0
        parts = []
        a = self.age_end(tp)
        if a is not None and a >= 65:
            cnt += 1
            parts.append(f"{N} aged")
        if truthy(tp.get("blind")):
            cnt += 1
            parts.append(f"{N} blind")
        if (joint or spouse_exempt) and spm:
            sa = self.age_end(spouse, spm.get("death_date"))
            if sa is not None and sa >= 65:
                cnt += 1
                parts.append(f"{spouse.get('name','spouse')} aged")
            if truthy(spouse.get("blind")):
                cnt += 1
                parts.append(f"{spouse.get('name','spouse')} blind")
        add = amt * cnt
        say("§63(f)", f"additional amounts: {cnt} x {fm(amt)} = {fm(add)}" + (f" ({', '.join(parts)})" if parts else ""))
        std = basic + add
        say("§63(c)(1)", f"standard deduction = basic {fm(basic)} + additional {fm(add)} = {fm(std)}")
        return std

    # ---- abode helpers ---------------------------------------------------
    def abode(self, r):
        if r.get("abode") is not None:
            a = str(r["abode"]).lower()
            if a in ("none", "half_or_less", "more_than_half", "entire_year"):
                return a
            warn(f"unknown abode '{a}'")
        if r.get("abode_months") is not None:
            m = float(r["abode_months"])
            return "entire_year" if m >= 12 else "more_than_half" if m > 6 else "half_or_less" if m > 0 else "none"
        if truthy(r.get("lives_with_taxpayer", False)):
            return "entire_year"
        return "none"

    def furnishes_household(self, r):
        v = r.get("household_maintained_by_taxpayer")
        if v is None:
            v = self.tp.get("maintains_household", False)
        return truthy(v)

    # ---- §152 ------------------------------------------------------------
    def is_dependent(self, r):
        d = self._deps_cache.get(id(r)) if hasattr(self, "_deps_cache") else None
        if d is None:
            self.dependents(nra(self.tp.get("nonresident_alien", False), self.Y), quiet=True)
            d = self._deps_cache[id(r)]
        return d["dependent"], d

    def dependents(self, tp_nra, quiet=False):
        Y, end, N = self.Y, self.end, self.name
        self._deps_cache = {}
        out = []
        for i, r in enumerate(self.rels):
            name = r.get("name", f"relative {i+1}")
            tok = reltok(r.get("relationship", "other"))
            of = str(r.get("of", "taxpayer")).lower()
            res = {"name": name, "tok": tok, "dependent": False, "qc": False, "qr": False, "via_h_only": False,
                   "of": "spouse" if of == "spouse" else "taxpayer"}
            self._deps_cache[id(r)] = res
            out.append(res)
            if of == "spouse":
                # On a joint return both spouses are taxpayers (§1(a)(1), §151(c)): a dependent of the spouse
                # is a dependent of "the taxpayer" for the joint exemptions.
                if not self.joint:
                    if not quiet:
                        say("§152", f"{name}: relative of the spouse, but no joint return: not counted for {N}")
                    continue
                tp = self.spouse_person
            else:
                tp = self.tp
            tp_dep = truthy(tp.get("is_dependent_of_another"))
            tbirth = self.birth(tp)
            b = pdate(r.get("birth_date"))
            dd = pdate(r.get("death_date"))
            if (b and b > end) or (dd and dd < date(Y, 1, 1)):
                if not quiet:
                    say("§152", f"{name}: not alive during {Y}: not a dependent")
                continue
            ab = self.abode(r)
            # qualifying child (c)
            rel_ok = tok in ("CHILD", "DESC_CHILD", "SIBLING", "STEPSIBLING", "NIBLING", "STEPNIBLING", "DESC_SIB")
            age = self.age_end(r, r.get("death_date"))
            if r.get("younger_than_taxpayer") is not None:
                younger = truthy(r["younger_than_taxpayer"])
            elif b and tbirth:
                younger = b > tbirth
            elif age is not None and self.age_end(tp) is not None:
                younger = age < self.age_end(tp)
            else:
                younger = tok in ("CHILD", "DESC_CHILD")
                if not quiet:
                    say("§152(c)(3)", f"{name}: taxpayer's birth date unknown; "
                        + ("assumed younger than the taxpayer (descendant)" if younger else "assumed NOT younger than the taxpayer"))
            age_ok = (age is not None and age < 25 and younger)
            if age is None and not quiet:
                warn(f"{name}: no birth_date/age_at_year_end; age requirement treated as not met")
            fj = r.get("filed_joint_return", False)
            joint_made = truthy(fj) and str(fj).lower() != "refund_only"
            joint_any = truthy(fj)
            qc = rel_ok and ab in ("more_than_half", "entire_year") and age_ok and not joint_made
            res["qc"] = qc
            # qualifying relative (d)
            rel_d = tok in ("CHILD", "DESC_CHILD", "SIBLING", "STEPSIBLING", "PARENT", "ANCESTOR",
                            "STEPPARENT", "NIBLING", "PIBLING", "INLAW")
            h = (ab == "entire_year" and truthy(r.get("member_of_taxpayer_household", True))
                 and not truthy(r.get("was_taxpayer_spouse_during_year", False)))
            no_income = money(r.get("income")) == 0
            qc_other = truthy(r.get("qualifying_child_of_another_taxpayer", False))
            qr = (rel_d or h) and no_income and not qc and not qc_other
            res["qr"] = qr
            res["via_h_only"] = qr and not rel_d
            dep = qc or qr
            reason = []
            if dep and tp_dep:
                dep = False
                reason.append("§152(b)(1): taxpayer is himself a dependent, so has no dependents")
            if dep and joint_any:
                dep = False
                reason.append("§152(b)(2): made a joint return with spouse")
            res["dependent"] = dep
            res["hoh_qc"] = qc and not (truthy(r.get("married_at_year_end", False)) and joint_any)
            if not quiet:
                if dep:
                    say("§152", f"{name} ({r.get('relationship')}): dependent as a "
                                + ("qualifying child (§152(c))" if qc else
                                   "qualifying relative (§152(d)" + (", household member (H) only)" if res["via_h_only"] else ")")))
                else:
                    bits = []
                    if not (qc or qr):
                        if not rel_ok and not rel_d and not h:
                            bits.append("relationship not covered by §152(c)(2)/(d)(2)")
                        else:
                            if rel_ok:
                                if ab not in ("more_than_half", "entire_year"):
                                    bits.append("not same abode more than half the year (§152(c)(1)(B))")
                                if not age_ok:
                                    bits.append("age requirement not met (§152(c)(3))")
                                if joint_made:
                                    bits.append("filed a joint return (§152(c)(1)(E))")
                            if not no_income:
                                bits.append("has income (§152(d)(1)(B))")
                            if qc_other:
                                bits.append("qualifying child of another taxpayer (§152(d)(1)(D))")
                    bits += reason
                    say("§152", f"{name} ({r.get('relationship')}): not a dependent - " + "; ".join(bits or ["conditions not met"]))
        return out

    # ---- §2(a) --------------------------------------------------------------
    def surviving_spouse(self, deps):
        Y, N = self.Y, self.name
        cands = []
        for m in self.marriages:
            dt = pdate(m.get("death_date"))
            if dt and dt.year in (Y - 1, Y - 2):
                cands.append(m)
        if not cands:
            return False
        m = max(cands, key=lambda m: pdate(m["death_date"]))
        dt = pdate(m["death_date"])
        sp = m.get("spouse") or {}
        # (2)(A) remarried
        for o in self.marriages:
            st = pdate(o.get("start_date"))
            if o is not m and st and st > dt and st <= self.end:
                say("§2(a)(2)(A)", f"{N} remarried before the close of {Y}: not a surviving spouse")
                return False
        # (2)(B) joint return could have been made in the year of death
        sep = truthy(m.get("legally_separated")) and not m.get("legal_separation_date")
        sd = pdate(m.get("legal_separation_date"))
        if sd and sd <= dt:
            sep = True
        if sep or nra(self.tp.get("nonresident_alien", False), dt.year) or nra(sp.get("nonresident_alien", False), dt.year):
            say("§2(a)(2)(B)", f"a joint return could not have been made for {dt.year}: not a surviving spouse")
            return False
        for d, r in zip(deps, self.rels):
            if d.get("of") == "spouse":
                continue
            if d["tok"] in ("CHILD", "STEPCHILD") and d["dependent"] and self.abode(r) == "entire_year" \
                    and self.furnishes_household(r):
                say("§2(a)", f"{N}: spouse {sp.get('name','')} died {dt.isoformat()} (within the two preceding years), no remarriage, "
                             f"joint return possible, and maintains a household that is the principal abode of dependent "
                             f"{d['name']} ({r.get('relationship')}): surviving spouse")
                return True
        say("§2(a)(1)(B)", f"{N}: spouse died {dt.isoformat()} but no dependent son/stepson/daughter/stepdaughter lives in a household "
                           "maintained by the taxpayer: not a surviving spouse")
        return False

    # ---- §2(b) ----------------------------------------------------------------
    def head_of_household(self, deps, spm, legal_married, married, died_in_year, sp_nra, tp_nra):
        N = self.name
        # §2(b)(2) status determination
        if spm:
            if sp_nra:
                unmarried = True
                say("§2(b)(2)(B)", "spouse is a nonresident alien: taxpayer considered not married")
            elif died_in_year:
                unmarried = False
                say("§2(b)(2)(C)", "spouse died during the year: taxpayer considered married at the close of the year")
            else:
                # §2(b) never refers to §7703(b); its own §2(b)(2) rules decide the status, so the
                # "living apart" rule of §7703(b) is not applied here (only legal separation, NRA spouse, death).
                unmarried = not legal_married
                if legal_married and not married:
                    say("§2(b)(2)", f"{N}: not married under §7703(b), but §2(b) does not refer to §7703(b): "
                                    "still married for head-of-household purposes")
        else:
            unmarried = True
        if not unmarried:
            return False
        if tp_nra:
            say("§2(b)(3)(A)", f"{N} is a nonresident alien: not a head of household")
            return False
        for d, r in zip(deps, self.rels):
            if d.get("of") == "spouse":
                continue
            ab = self.abode(r)
            # (A)(i)
            if d.get("hoh_qc") and ab in ("more_than_half", "entire_year") and self.furnishes_household(r):
                say("§2(b)(1)(A)(i)", f"{N} maintains a household that is for more than half the year the principal abode of "
                                      f"qualifying child {d['name']}: head of household")
                return True
            # (A)(ii)
            if d["dependent"] and ab in ("more_than_half", "entire_year") and self.furnishes_household(r):
                if d["via_h_only"]:
                    say("§2(b)(3)(B)", f"{d['name']} is a dependent only as a household member under §152(d)(2)(H): "
                                       "cannot make taxpayer a head of household")
                    continue
                say("§2(b)(1)(A)(ii)", f"{N} maintains a household that is for more than half the year the principal abode of "
                                       f"dependent {d['name']}: head of household")
                return True
            # (B)
            if d["tok"] == "PARENT" and d["dependent"] and ab in ("entire_year",) and self.furnishes_household(r):
                say("§2(b)(1)(B)", f"{N} maintains a household that is the principal abode of dependent parent {d['name']}: head of household")
                return True
        say("§2(b)", f"{N} is not a head of household")
        return False


# --------------------------------------------------------------------------
def main(argv):
    if len(argv) != 2:
        print("usage: tax.py case.json", file=sys.stderr)
        return 2
    with open(argv[1]) as f:
        case = json.load(f)
    check_keys(case, {"description", "question", "tax", "year", "taxpayer", "marriages", "files_jointly",
                      "relatives", "employer", "employees", "notes"}, "case")
    Y = int(case["year"])
    say("case", f"tax year {Y}, taxpayer {(case.get('taxpayer') or {}).get('name', 'taxpayer')}")
    et = Employer(case, Y).tax()
    it = Income(case, Y).run()
    total = et + it
    say("total", f"employer excise tax {fm(et)} + income tax {fm(it)} = {fm(total)}")
    print(f"= {int(total.quantize(D(1), rounding=ROUND_HALF_UP))}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
