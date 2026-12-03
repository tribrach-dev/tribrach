#!/usr/bin/env python3
"""Tax model of the statutes in ../statute.md

    python3 tax.py <case.json>

Prints one trace line per step (naming the subsection applied) and a last line
"= <tax in whole dollars>".  The input format is documented in INPUT.md.

Statutes modelled: §3301 (employer excise tax), §3306 (employer, wages,
employment), §1 (rates), §63 (taxable income, standard deduction), §2
(surviving spouse, head of household), §7703 (marital status), §151
(exemptions), §152 (dependents), §68 (limit on itemized deductions).
Nothing outside those statutes is applied.  Where the statutes are silent a
choice is made explicit in the trace or in INPUT.md.
"""
import sys
import json
import re
import math
import copy
import calendar
import datetime
from datetime import date
from decimal import Decimal as D, ROUND_HALF_UP


class InputError(Exception):
    pass


# --------------------------------------------------------------------------
# helpers
# --------------------------------------------------------------------------
MONTHS = {m: i + 1 for i, m in enumerate(
    ["january", "february", "march", "april", "may", "june", "july",
     "august", "september", "october", "november", "december"])}
for _m, _i in list(MONTHS.items()):
    MONTHS[_m[:3]] = _i
MONTHS["sept"] = 9


def pdate(v, what="date"):
    if v is None:
        return None
    if isinstance(v, date):
        return v
    s = str(v).strip()
    m = re.fullmatch(r"(\d{4})-(\d{1,2})-(\d{1,2})", s)
    if m:
        y, mo, d = map(int, m.groups())
    else:
        m = re.fullmatch(r"([A-Za-z]+)\.?\s+(\d{1,2})(?:st|nd|rd|th)?,?\s+(\d{4})", s)
        if m and m.group(1).lower() in MONTHS:
            mo, d, y = MONTHS[m.group(1).lower()], int(m.group(2)), int(m.group(3))
        else:
            m = re.fullmatch(r"(\d{1,2})(?:st|nd|rd|th)?\s+([A-Za-z]+)\.?,?\s+(\d{4})", s)
            if m and m.group(2).lower() in MONTHS:
                d, mo, y = int(m.group(1)), MONTHS[m.group(2).lower()], int(m.group(3))
            else:
                m = re.fullmatch(r"(\d{1,2})/(\d{1,2})/(\d{4})", s)
                if not m:
                    raise InputError("cannot read %s %r (use YYYY-MM-DD)" % (what, v))
                mo, d, y = map(int, m.groups())
    try:
        return date(y, mo, d)
    except ValueError:
        raise InputError("invalid %s %r" % (what, v))


def add_years(d, n):
    try:
        return d.replace(year=d.year + n)
    except ValueError:  # Feb 29
        return date(d.year + n, 3, 1)


def money(v, what="amount"):
    if v is None:
        return D(0)
    if isinstance(v, bool):
        raise InputError("%s must be a number" % what)
    if isinstance(v, str):
        v = v.replace("$", "").replace(",", "").strip()
    try:
        return D(str(v))
    except Exception:
        raise InputError("%s must be a number, got %r" % (what, v))


def fmt(x):
    x = D(x)
    if x == x.to_integral_value():
        return "{:,}".format(int(x))
    q = x.quantize(D("0.01"))
    if q == x:
        return "{:,.2f}".format(x)
    return "{:,.4f}".format(x).rstrip("0")


def truthy(v, default=False):
    if v is None:
        return default
    if isinstance(v, str):
        return v.strip().lower() in ("true", "yes", "y", "1")
    return bool(v)


def warn(msg):
    print("warning: " + msg, file=sys.stderr)


def check_keys(obj, allowed, where):
    for k in obj:
        if k not in allowed:
            warn("unknown key %r in %s (ignored)" % (k, where))


# --------------------------------------------------------------------------
# relationships
# --------------------------------------------------------------------------
REL_ALIASES = {
    "son": "child", "daughter": "child", "adopted_child": "child",
    "grandson": "grandchild", "granddaughter": "grandchild",
    "descendant_of_child": "grandchild", "great_grandchild": "grandchild",
    "brother": "sibling", "sister": "sibling",
    "stepbrother": "stepsibling", "stepsister": "stepsibling",
    "niece": "child_of_sibling", "nephew": "child_of_sibling",
    "father": "parent", "mother": "parent",
    "grandparent": "ancestor", "grandfather": "ancestor", "grandmother": "ancestor",
    "great_grandparent": "ancestor",
    "stepfather": "stepparent", "stepmother": "stepparent",
    "uncle": "aunt_uncle", "aunt": "aunt_uncle",
    "stepson": "stepchild", "stepdaughter": "stepchild",
    "son_in_law": "in_law", "daughter_in_law": "in_law", "father_in_law": "in_law",
    "mother_in_law": "in_law", "brother_in_law": "in_law", "sister_in_law": "in_law",
    "unrelated": "other", "none": "other", "friend": "other", "": "other",
}
# relationship -> (is §152(c)(2) relationship, §152(d)(2) letter or None)
REL_TABLE = {
    "child": (True, "(A)"),
    "grandchild": (True, "(A)"),
    "sibling": (True, "(B)"),
    "stepsibling": (True, "(B)"),
    "child_of_sibling": (True, "(E)"),           # descendant of a sibling (c)(2)(B); son/daughter of sibling (d)(2)(E)
    "descendant_of_sibling": (True, None),       # more remote descendant of a sibling
    "descendant_of_stepsibling": (True, None),   # any descendant of a stepbrother/stepsister
    "parent": (False, "(C)"),
    "ancestor": (False, "(C)"),
    "stepparent": (False, "(D)"),
    "aunt_uncle": (False, "(F)"),
    "in_law": (False, "(G)"),
    "stepchild": (False, None),                  # not listed in (c)(2)(A)/(d)(2)(A); only (d)(2)(H) can apply
    "other": (False, None),
}


def norm_rel(r):
    r = str(r or "").strip().lower().replace(" ", "_").replace("-", "_")
    r = REL_ALIASES.get(r, r)
    if r not in REL_TABLE:
        raise InputError("unknown relation %r; use one of: %s" % (
            r, ", ".join(sorted(REL_TABLE))))
    return r


# --------------------------------------------------------------------------
# data classes
# --------------------------------------------------------------------------
PERSON_KEYS = {
    "birth", "age_at_year_end", "death", "relation", "abode", "member_of_household",
    "gross_income", "earned_income", "agi_deductions", "blind", "nonresident_alien",
    "dependent_of_another", "qualifying_child_of_other_taxpayer", "filed_joint_return",
    "married_at_close", "itemizes", "penal_commitments", "note",
    "relation_to_spouse", "abode_with_spouse", "joint_return_only_for_refund"}


def periods(v, what):
    out = []
    for p in v or []:
        if not isinstance(p, dict):
            raise InputError("%s: each period must be {\"from\":..,\"to\":..}" % what)
        out.append((pdate(p.get("from"), what) if p.get("from") else None,
                    pdate(p.get("to"), what) if p.get("to") else None))
    return out


class Person:
    def __init__(self, name, d):
        d = d or {}
        check_keys(d, PERSON_KEYS, "person %s" % name)
        self.name = name
        self.birth = pdate(d.get("birth"), "birth of " + name) if d.get("birth") else None
        self.age_end = d.get("age_at_year_end")
        self.death = pdate(d.get("death"), "death of " + name) if d.get("death") else None
        self.relation = norm_rel(d["relation"]) if d.get("relation") is not None else None
        self.abode = d.get("abode", False)
        # facts relative to the taxpayer's spouse (used only for a joint return)
        self.rel_spouse = norm_rel(d["relation_to_spouse"]) if d.get("relation_to_spouse") is not None else None
        self.abode_spouse = d.get("abode_with_spouse")
        self.joint_refund_only = truthy(d.get("joint_return_only_for_refund"))
        self.member = d.get("member_of_household")
        self.gross = money(d.get("gross_income"), "gross_income of " + name)
        self.earned = d.get("earned_income")
        self.agi_ded = money(d.get("agi_deductions"), "agi_deductions of " + name)
        self.blind = truthy(d.get("blind"))
        self.nra = d.get("nonresident_alien", False)
        self.dep_other = truthy(d.get("dependent_of_another"))
        self.qc_other = truthy(d.get("qualifying_child_of_other_taxpayer"))
        self.joint_filed = truthy(d.get("filed_joint_return"))
        self.married_close = truthy(d.get("married_at_close"))
        self.itemizes = truthy(d.get("itemizes"))
        self.penal = periods(d.get("penal_commitments"), "penal_commitments of " + name)

    def is_nra(self, year):
        v = self.nra
        if isinstance(v, list):
            return year in [int(x) for x in v]
        return truthy(v)

    def committed_on(self, d):
        for a, b in self.penal:
            if (a is None or a <= d) and (b is None or d <= b):
                return True
        return False


class Marriage:
    def __init__(self, d):
        check_keys(d, {"spouses", "date", "ended", "legally_separated", "note"}, "marriage")
        sp = d.get("spouses")
        if not (isinstance(sp, list) and len(sp) == 2):
            raise InputError("a marriage needs \"spouses\": [name, name]")
        self.a, self.b = sp
        self.start = pdate(d.get("date"), "marriage date")
        self.ended = pdate(d.get("ended"), "marriage end") if d.get("ended") else None
        self.sep = pdate(d.get("legally_separated"), "legal separation") if d.get("legally_separated") else None

    def involves(self, n):
        return n in (self.a, self.b)

    def other(self, n):
        return self.b if n == self.a else self.a

    def active(self, d):
        return (self.start <= d and (self.ended is None or d < self.ended)
                and (self.sep is None or d < self.sep))


LINE_KEYS = {
    "payer", "employee", "count", "date", "year", "service_date", "amount", "medium", "service",
    "location", "is_employee", "employer_kind", "american_employer", "employee_us_citizen",
    "employee_relation", "employee_age", "employee_birth", "employee_is_student",
    "employee_is_spouse_of_student", "employee_is_patient", "employee_is_student_nurse",
    "employee_committed_to_penal_institution", "alien_h2a", "service_in_course_of_business",
    "payment_type", "plan_generally", "termination_reason", "would_have_been_paid_anyway",
    "payee", "employee_death_year", "note"}


class Line:
    def __init__(self, idx, d, default_payer):
        check_keys(d, LINE_KEYS, "wages[%d]" % idx)
        self.idx = idx
        self.d = d
        self.payer = d.get("payer", default_payer)
        self.employee = d.get("employee")
        self.count = int(d.get("count", 1))
        if self.count < 1:
            raise InputError("wages[%d]: count must be >= 1" % idx)
        if d.get("date"):
            self.date = pdate(d["date"], "wages date")
            self.date_given = True
        elif d.get("year") is not None:
            # a bare year means 31 December; python dates stop at 9999, later years are clamped
            self.date = date(min(int(d["year"]), 9999), 12, 31)
            self.date_given = False
        else:
            raise InputError("wages[%d]: needs \"date\" or \"year\"" % idx)
        self.year = int(d["year"]) if (not self.date_given and d.get("year") is not None) else self.date.year
        self.sdate = pdate(d["service_date"], "service_date") if d.get("service_date") else self.date
        self.amount = money(d.get("amount"), "wages amount")
        self.medium = str(d.get("medium", "cash")).lower()
        self.service = str(d.get("service", "general")).lower()
        if self.medium not in ("cash", "other"):
            raise InputError("wages[%d]: medium must be \"cash\" or \"other\"" % idx)
        if self.service not in ("general", "agricultural", "domestic"):
            raise InputError("wages[%d]: service must be general, agricultural or domestic" % idx)
        self.location = str(d.get("location", "us")).lower()
        if self.location not in ("us", "outside_us", "contiguous_country_with_agreement"):
            raise InputError("wages[%d]: location must be us, outside_us or "
                             "contiguous_country_with_agreement" % idx)
        self.ptype = str(d.get("payment_type", "remuneration")).lower()
        if self.ptype not in ("remuneration", "disability_plan", "death_plan", "termination_payment"):
            raise InputError("wages[%d]: bad payment_type" % idx)
        self.payee = str(d.get("payee", "employee")).lower()

    def label(self):
        who = self.employee if self.employee else "employee group"
        return "wages[%d] (%s%s)" % (self.idx, who, " x%d" % self.count if self.count > 1 else "")


# --------------------------------------------------------------------------
# rate tables  (upper bound, base tax, rate, lower bound)   -- §1
# --------------------------------------------------------------------------
def _tbl(rows):
    out = []
    for up, base, rate, low in rows:
        out.append((None if up is None else D(up), D(base), D(rate), D(low)))
    return out


TABLES = {
    "1(a)": _tbl([("36900", "0", "0.15", "0"), ("89150", "5535", "0.28", "36900"),
                  ("140000", "20165", "0.31", "89150"), ("250000", "35928.50", "0.36", "140000"),
                  (None, "75528.50", "0.396", "250000")]),
    "1(b)": _tbl([("29600", "0", "0.15", "0"), ("76400", "4440", "0.28", "29600"),
                  ("127500", "17544", "0.31", "76400"), ("250000", "33385", "0.36", "127500"),
                  (None, "77485", "0.396", "250000")]),
    "1(c)": _tbl([("22100", "0", "0.15", "0"), ("53500", "3315", "0.28", "22100"),
                  ("115000", "12107", "0.31", "53500"), ("250000", "31172", "0.36", "115000"),
                  (None, "79772", "0.396", "250000")]),
    "1(d)": _tbl([("18450", "0", "0.15", "0"), ("44575", "2767.50", "0.28", "18450"),
                  ("70000", "10082.50", "0.31", "44575"), ("125000", "17964.25", "0.36", "70000"),
                  (None, "37764.25", "0.396", "125000")]),
}
ROMAN = ["(i)", "(ii)", "(iii)", "(iv)", "(v)"]

TOP_KEYS = {"description", "question", "expected", "tax", "year", "taxpayer", "people",
            "marriages", "filing", "household", "employer", "wages", "include", "note",
            "taxpayer_type"}


# --------------------------------------------------------------------------
# the model
# --------------------------------------------------------------------------
class Model:
    def __init__(self, case):
        check_keys(case, TOP_KEYS, "the case")
        if "year" not in case or "taxpayer" not in case:
            raise InputError("the case needs \"year\" and \"taxpayer\"")
        self.Y = int(case["year"])
        if self.Y < 1:
            raise InputError("year must be a positive integer")
        # python dates stop at year 9999: for a later tax year the year boundaries are clamped to
        # 9999 (every fact date is then earlier than the year end); self.Y keeps the real number
        yc = min(self.Y, 9999)
        self.jan1 = date(yc, 1, 1)
        self.dec31 = date(yc, 12, 31)
        self.ydays = 366 if calendar.isleap(self.Y) else 365
        self.tpn = case["taxpayer"]
        self.ttype = str(case.get("taxpayer_type", "individual")).lower()
        if self.ttype not in ("individual", "estate", "trust", "common_trust_fund", "partnership"):
            raise InputError("taxpayer_type must be individual, estate, trust, common_trust_fund or partnership")
        self.people = {}
        for n, d in (case.get("people") or {}).items():
            self.people[n] = Person(n, d)
        self.marriages = [Marriage(m) for m in case.get("marriages") or []]
        for m in self.marriages:
            for n in (m.a, m.b):
                self.people.setdefault(n, Person(n, {}))
        self.people.setdefault(self.tpn, Person(self.tpn, {}))
        self.tp = self.people[self.tpn]
        f = case.get("filing") or {}
        check_keys(f, {"joint", "deduction", "itemized_deductions", "agi_deductions",
                       "adjusted_gross_income"}, "filing")
        self.f_joint = truthy(f.get("joint"))
        self.f_deduction = str(f.get("deduction", "standard")).lower()
        if self.f_deduction not in ("standard", "itemized"):
            raise InputError("filing.deduction must be \"standard\" or \"itemized\"")
        self.itemized = money(f.get("itemized_deductions"), "itemized_deductions")
        if "deduction" not in f and self.itemized > 0:
            warn("itemized_deductions given but filing.deduction not \"itemized\": standard deduction used")
        self.f_agi_ded = money(f.get("agi_deductions"), "filing.agi_deductions")
        self.f_agi = f.get("adjusted_gross_income")
        h = case.get("household") or {}
        check_keys(h, {"taxpayer_furnishes_over_half_cost", "spouse_absent_last_6_months"}, "household")
        self.maintains = truthy(h.get("taxpayer_furnishes_over_half_cost"))
        self.spouse_absent = truthy(h.get("spouse_absent_last_6_months"))
        e = case.get("employer") or {}
        check_keys(e, {"kind", "american", "days"}, "employer")
        self.emp_kind = str(e.get("kind", "private")).lower()
        if self.emp_kind not in ("private", "us_government", "state", "foreign_government",
                                 "international_organization", "school", "hospital",
                                 "nurses_training_school"):
            raise InputError("employer.kind unknown: %s" % self.emp_kind)
        self.emp_american = truthy(e.get("american"), True)
        self.days = {}
        for yk, v in (e.get("days") or {}).items():
            check_keys(v, {"days_with_employee", "days_with_5_agricultural"}, "employer.days")
            self.days[int(yk)] = (int(v.get("days_with_employee", 0)),
                                  int(v.get("days_with_5_agricultural", 0)))
        self.lines = []
        for i, d in enumerate(case.get("wages") or []):
            ln = Line(i, d, self.tpn)
            if ln.payer != self.tpn:
                warn("wages[%d] paid by %s, not the taxpayer: ignored" % (i, ln.payer))
                continue
            self.lines.append(ln)
        inc = case.get("include") or ["income", "employer"]
        self.include = set(inc)
        self.out = []

    # -- tracing ---------------------------------------------------------
    def t(self, ref, msg):
        line = "[%s] %s" % (ref, msg)
        self.out.append(line)
        print(line)

    # -- person facts ----------------------------------------------------
    def age_by(self, p, d):
        """completed years at date d, or None"""
        if p.birth:
            return d.year - p.birth.year - ((d.month, d.day) < (p.birth.month, p.birth.day))
        return None

    def attained(self, p, n, d):
        """has p attained age n on or before date d? None if unknown"""
        if p.birth:
            return add_years(p.birth, n) <= d
        if p.age_end is not None and d == self.dec31:
            return int(p.age_end) >= n
        return None

    def alive_range(self, p):
        s = max(p.birth, self.jan1) if p.birth else self.jan1
        e = min(p.death, self.dec31) if p.death else self.dec31
        return (s, e) if s <= e else None

    def abode_days(self, p):
        ar = self.alive_range(p)
        if not ar:
            return 0, 0
        alive = (ar[1] - ar[0]).days + 1
        v = p.abode
        if v is True or (isinstance(v, str) and v.lower() in ("true", "yes")):
            return alive, alive
        if v is False or v is None or (isinstance(v, str) and v.lower() in ("false", "no")):
            return 0, alive
        if isinstance(v, (int, float)):
            return min(int(v), alive), alive
        if isinstance(v, list):
            tot = 0
            for a, b in periods(v, "abode of " + p.name):
                a = max(a or self.jan1, ar[0])
                b = min(b or self.dec31, ar[1])
                if a <= b:
                    tot += (b - a).days + 1
            return min(tot, alive), alive
        raise InputError("abode of %s must be true/false, a number of days, or a list of periods" % p.name)

    def abode_half(self, p):
        a, _ = self.abode_days(p)
        return a * 2 > self.ydays

    def abode_whole(self, p):
        a, alive = self.abode_days(p)
        return alive > 0 and a >= alive

    # -- marital facts (§7703(a), §2(b)(2)) -------------------------------
    def current_marriage(self):
        """(marriage, spouse Person, date of determination) under §7703(a)(1); else None"""
        best = None
        for m in self.marriages:
            if not m.involves(self.tpn) or m.start > self.dec31:
                continue
            sp = self.people[m.other(self.tpn)]
            if sp.death and sp.death < self.jan1:
                continue
            d = self.dec31
            if sp.death and sp.death <= self.dec31:
                d = sp.death
            if m.active(d):
                cand = (d == self.dec31, m, sp, d)
                if best is None or (cand[0] and not best[0]):
                    best = cand
        return None if best is None else best[1:]

    def was_spouse_any_time(self, p, tpn=None):
        tpn = tpn or self.tpn
        for m in self.marriages:
            if m.involves(tpn) and m.involves(p.name):
                if m.start <= self.dec31 and (m.ended is None or m.ended >= self.jan1) \
                        and not (p.death and p.death < self.jan1):
                    return True
        return False

    # -- dependents (§152) ----------------------------------------------
    def evaluate_dependents(self):
        self.deps = {}
        self.dep_h_only = set()
        self.qc_not_dep = {}
        self._eval_dependents(self.tp, "taxpayer", self.deps, self.dep_h_only, self.qc_not_dep)

    def add_spouse_dependents(self, spouse):
        """Joint return: each spouse is a taxpayer (see INPUT.md), so a person who is a dependent of the
        spouse is also an exemption on the joint return.  The person's relation to and abode with the
        spouse are `relation_to_spouse` / `abode_with_spouse` (default: the same as for the taxpayer)."""
        deps, h_only, nodep = {}, set(), {}
        self._eval_dependents(spouse, "spouse", deps, h_only, nodep)
        for n, kind in deps.items():
            if n not in self.deps:
                self.deps[n] = kind
                self.joint_spouse_deps.add(n)

    def _view(self, p, side):
        if side != "spouse":
            return p
        q = copy.copy(p)
        if p.rel_spouse is not None:
            q.relation = p.rel_spouse
        if p.abode_spouse is not None:
            q.abode = p.abode_spouse
        return q

    def _eval_dependents(self, tpers, side, deps, h_only, qc_not_dep):
        tag = "" if side == "taxpayer" else " (as a dependent of the spouse %s)" % tpers.name
        if tpers.dep_other:
            self.t("152(b)(1)", "%s is a dependent of another taxpayer, so is treated as having no "
                                "dependents" % tpers.name)
            return
        for n, p0 in self.people.items():
            if n == tpers.name:
                continue
            p = self._view(p0, side)
            if p.relation is None and not p.abode:
                continue  # nothing is known that could make the person a dependent (a bare spouse, etc.)
            rel = p.relation or "other"
            if self.alive_range(p) is None:
                self.t("152", "%s was not alive during %d: not a dependent%s" % (n, self.Y, tag))
                continue
            is_rel_c, letter = REL_TABLE[rel]
            # qualifying child, §152(c) (everything except (c)(1)(E), tested below)
            qc = False
            why = []
            if not is_rel_c:
                why.append("relationship %s is not within (c)(2)" % rel)
            else:
                a, _ = self.abode_days(p)
                ok_abode = self.abode_half(p)
                if not ok_abode:
                    why.append("principal abode with taxpayer only %d of %d days, not more than half (c)(1)(B)" % (a, self.ydays))
                if p.birth:
                    under25 = add_years(p.birth, 25) > self.dec31
                elif p.age_end is not None:
                    under25 = int(p.age_end) < 25
                else:
                    under25 = True
                    self.t("152(c)(3)", "age of %s unknown: assuming less than 25 years old at the end of the "
                                        "year" % n)
                if not under25:
                    why.append("not less than 25 years old at end of year (c)(3)")
                younger = True
                if tpers.birth and p.birth:
                    younger = p.birth > tpers.birth
                elif tpers.age_end is not None and p.age_end is not None:
                    younger = int(p.age_end) < int(tpers.age_end)
                elif p.relation is not None:
                    self.t("152(c)(3)", "ages of taxpayer and %s not both known: assuming %s is younger than the "
                                        "taxpayer" % (n, n))
                if not younger:
                    why.append("not younger than the taxpayer (c)(3)")
                qc = ok_abode and under25 and younger
            if p.joint_filed:
                if p.joint_refund_only:
                    self.t("152(b)(2)", "%s made a joint return with a spouse (only for a claim of refund): "
                                        "not a dependent%s" % (n, tag))
                    if qc:
                        self.t("152(c)(1)(E)", "%s is still a qualifying child: the joint return was only for a "
                                               "claim of refund" % n)
                        qc_not_dep[n] = p
                else:
                    self.t("152(b)(2)", "%s made a joint return with a spouse: not a dependent, and not a "
                                        "qualifying child (c)(1)(E)%s" % (n, tag))
                continue
            if qc:
                self.t("152(c)", "%s is a qualifying child (%s; same principal abode for more than half of %d; "
                                 "under 25 and younger than the taxpayer)%s" % (n, rel, self.Y, tag))
                deps[n] = "qualifying child"
                continue
            # qualifying relative, §152(d)
            qr_why = []
            by_ag = letter is not None
            by_h = False
            if not by_ag:
                inh = (self.abode_whole(p) and truthy(p.member, True)
                       and not self.was_spouse_any_time(p, tpers.name))
                by_h = inh
            if not (by_ag or by_h):
                qr_why.append("no relationship in (d)(2)(A)-(G) and not a household member under (d)(2)(H)")
            if p.gross > 0:
                qr_why.append("has income %s (d)(1)(B)" % fmt(p.gross))
            if p.qc_other:
                qr_why.append("is a qualifying child of another taxpayer (d)(1)(D)")
            if not qr_why:
                how = "(d)(2)%s" % letter if by_ag else "(d)(2)(H) same principal abode and household member"
                self.t("152(d)", "%s is a qualifying relative (%s via %s; no income; not a qualifying child of "
                                 "any taxpayer)%s" % (n, rel, how, tag))
                deps[n] = "qualifying relative"
                if not by_ag:
                    h_only.add(n)
            else:
                self.t("152", "%s is not a dependent%s: %s" % (n, tag, "; ".join(why + qr_why)))

    def dependent_children_for_2a(self):
        return [n for n in self.deps
                if self.people[n].relation in ("child", "stepchild")]

    # -- §2(a) surviving spouse -----------------------------------------
    def surviving_spouse(self):
        res = None
        for m in self.marriages:
            if not m.involves(self.tpn):
                continue
            sp = self.people[m.other(self.tpn)]
            if not sp.death or sp.death.year not in (self.Y - 1, self.Y - 2):
                continue
            if not m.active(sp.death):
                continue
            dy = sp.death.year
            self.t("2(a)(1)(A)", "spouse %s died %s, within the two years immediately preceding %d" % (
                sp.name, sp.death.isoformat(), self.Y))
            if self.tp.is_nra(dy) or sp.is_nra(dy):
                self.t("2(a)(2)(B)", "a spouse was a nonresident alien in %d: no joint return could have been "
                                     "made; not a surviving spouse" % dy)
                continue
            self.t("2(a)(2)(B)", "a joint return could have been made for %d" % dy)
            remarried = [x for x in self.marriages if x is not m and x.involves(self.tpn)
                         and x.start > sp.death and x.start <= self.dec31]
            if remarried:
                self.t("2(a)(2)(A)", "taxpayer remarried before the close of %d: not a surviving spouse" % self.Y)
                continue
            kids = [n for n in self.dependent_children_for_2a()
                    if self.abode_whole(self.people[n])]
            if not kids:
                self.t("2(a)(1)(B)", "no dependent son/stepson/daughter/stepdaughter has the household as "
                                     "principal abode for the taxable year: not a surviving spouse")
                continue
            if not self.maintains:
                self.t("2(a)(1)", "taxpayer does not furnish over half the cost of maintaining the household: "
                                  "not a surviving spouse")
                continue
            self.t("2(a)(1)(B)", "taxpayer maintains a household that is the principal abode of dependent %s "
                                 "(deduction under §151 allowed)" % ", ".join(kids))
            res = sp
            break
        return res

    # -- §2(b) head of household ---------------------------------------
    def head_of_household(self, mc, surviving):
        if surviving:
            self.t("2(b)(1)", "taxpayer is a surviving spouse: not a head of household")
            return False
        if self.tp.is_nra(self.Y):
            self.t("2(b)(3)(A)", "taxpayer was a nonresident alien: not a head of household")
            return False
        married = False
        if mc is not None:
            _, sp, d = mc
            if sp.is_nra(self.Y):
                self.t("2(b)(2)(B)", "spouse %s was a nonresident alien during the year: taxpayer is "
                                     "considered not married" % sp.name)
            else:
                married = True
                if d != self.dec31:
                    self.t("2(b)(2)(C)", "spouse died during the taxable year: taxpayer is considered married")
        if married:
            self.t("2(b)(1)", "taxpayer is married at the close of the year: not a head of household")
            return False
        if not self.maintains:
            self.t("2(b)(1)", "taxpayer does not furnish over half the cost of maintaining a household: "
                              "not a head of household")
            return False
        for n in self.deps:
            p = self.people[n]
            if n in self.dep_h_only:
                continue  # §2(b)(3)(B)
            if self.deps[n] == "qualifying child":
                if self.abode_half(p):
                    self.t("2(b)(1)(A)(i)", "taxpayer maintains a household that is the principal abode, for "
                                            "more than half the year, of qualifying child %s" % n)
                    return True
            else:
                if self.abode_half(p):
                    self.t("2(b)(1)(A)(ii)", "taxpayer maintains a household that is the principal abode, for "
                                             "more than half the year, of dependent %s" % n)
                    return True
        for n, p in self.qc_not_dep.items():
            # qualifying child who made a joint return only for a refund: not a dependent (§152(b)(2)),
            # but still a qualifying child; excluded by §2(b)(1)(A)(i)(I)-(II) if married at the close
            if p.married_close:
                self.t("2(b)(1)(A)(i)", "qualifying child %s is married at the close of the year and is not a "
                                        "dependent by reason of §152(b)(2): does not count" % n)
                continue
            if self.abode_half(p):
                self.t("2(b)(1)(A)(i)", "taxpayer maintains a household that is the principal abode, for more "
                                        "than half the year, of qualifying child %s (not married at the close; "
                                        "not a dependent only because of the refund-only joint return)" % n)
                return True
        for n in self.deps:
            p = self.people[n]
            if p.relation == "parent" and n not in self.dep_h_only and self.abode_whole(p):
                self.t("2(b)(1)(B)", "taxpayer maintains a household that is the principal abode of dependent "
                                     "parent %s" % n)
                return True
        if self.dep_h_only:
            self.t("2(b)(3)(B)", "dependents %s qualify only under §152(d)(2)(H): cannot make taxpayer a head of "
                                 "household" % ", ".join(sorted(self.dep_h_only)))
        self.t("2(b)(1)", "no qualifying dependent living in the taxpayer's maintained household: "
                          "not a head of household")
        return False

    # -- §7703(b) --------------------------------------------------------
    def apart_rule(self, married, joint):
        if not married or joint:
            return False
        if not self.maintains or not self.spouse_absent:
            if self.spouse_absent and not self.maintains:
                self.t("7703(b)(2)", "taxpayer does not furnish over half the cost of the household")
            return False
        for n in self.deps:
            p = self.people[n]
            if p.relation in ("child", "stepchild") and self.abode_half(p):
                self.t("7703(b)", "separate return; household maintained for more than half the year as "
                                  "abode of child %s (deduction under §151); spouse not a member of the "
                                  "household in the last 6 months: taxpayer is not considered married" % n)
                return True
        return False

    # =====================================================================
    # income tax
    # =====================================================================
    def income_tax(self):
        Y = self.Y
        tp = self.tp
        self.t("1", "income tax for taxable year %d (calendar year) of %s" % (Y, self.tpn))
        if self.ttype != "individual":
            self.t("63(c)(6)(D)", "taxpayer is an %s: standard deduction is zero; §1 imposes its rates only on "
                                  "individuals, so no income tax is imposed by these statutes" % self.ttype)
            return D(0)
        self.joint_spouse_deps = set()
        self.evaluate_dependents()
        mc = self.current_marriage()
        if mc is None:
            self.t("7703(a)", "%s is not married (no marriage in force at the close of %d or at a spouse's "
                              "death during it)" % (self.tpn, Y))
        else:
            m, sp, d = mc
            self.t("7703(a)(1)", "%s is married to %s, determined as of %s%s" % (
                self.tpn, sp.name, d.isoformat(), " (time of the spouse's death)" if d != self.dec31 else ""))
        if self.marriages:
            for m in self.marriages:
                if m.involves(self.tpn) and m.sep and m.sep <= self.dec31 and mc is None:
                    self.t("7703(a)(2)", "legally separated under a decree: not considered married")
        married_a = mc is not None
        spouse = mc[1] if mc else None

        # joint return?
        joint = False
        if self.f_joint:
            if not married_a:
                self.t("1(a)(1)", "joint return requested but taxpayer is not married: separate treatment")
            elif tp.is_nra(Y) or spouse.is_nra(Y):
                self.t("2(a)(2)(B)", "a spouse was a nonresident alien during the year: no joint return may "
                                     "be made")
            else:
                joint = True
                self.t("1(a)(1)", "taxpayer and %s make a single return jointly" % spouse.name)
                self.add_spouse_dependents(spouse)

        ss = None if married_a else self.surviving_spouse()
        if married_a and not joint:
            pass
        surviving = ss is not None
        if surviving:
            self.t("2(a)", "%s is a surviving spouse" % self.tpn)

        hoh = self.head_of_household(mc, surviving) if not joint else False
        if joint:
            self.t("2(b)(1)", "joint return: taxpayer is married, not a head of household")
        if hoh:
            self.t("2(b)", "%s is a head of household" % self.tpn)

        married_73 = married_a
        if married_a and self.apart_rule(married_a, joint):
            married_73 = False

        # AGI
        gross = tp.gross
        agi_ded = tp.agi_ded + self.f_agi_ded
        if joint:
            gross += spouse.gross
            agi_ded += spouse.agi_ded
        if self.f_agi is not None:
            agi = money(self.f_agi, "adjusted_gross_income")
            self.t("63(b)", "adjusted gross income given as %s" % fmt(agi))
        else:
            agi = gross - agi_ded
            self.t("63(b)", "gross income %s%s - deductions allowed in arriving at AGI %s = adjusted gross "
                            "income %s" % (fmt(gross), " (both spouses)" if joint else "", fmt(agi_ded), fmt(agi)))

        # status for rates and applicable amounts
        if joint:
            status = "1(a)(1)"
            app_amount = D(300000)
            app_ref = "68(b)(1)(A)"
        elif surviving:
            status = "1(a)(2)"
            app_amount = D(300000)
            app_ref = "68(b)(1)(A)"
        elif hoh:
            status = "1(b)"
            app_amount = D(275000)
            app_ref = "68(b)(1)(B)"
        elif not married_73:
            status = "1(c)"
            app_amount = D(250000)
            app_ref = "68(b)(1)(C)"
        else:
            status = "1(d)"
            app_amount = D(150000)
            app_ref = "68(b)(1)(D)"
        self.t(status, {"1(a)(1)": "married individual filing a joint return",
                        "1(a)(2)": "surviving spouse",
                        "1(b)": "head of household",
                        "1(c)": "unmarried individual (not surviving spouse or head of household)",
                        "1(d)": "married individual filing a separate return"}[status])
        table = TABLES["1(" + status[2] + ")"]

        # who has a spouse exemption (151(b))
        exempt_holders = []   # names whose personal exemption is allowed
        tp_amt_zero = tp.dep_other
        # ---- deductions ----
        itemizing = self.f_deduction == "itemized"
        in_18_25 = 2018 <= Y <= 2025

        # exemption amount
        base_ex = D(0) if in_18_25 else D(2000)
        if in_18_25:
            self.t("151(d)(5)", "taxable year %d begins after 2017 and before 2026: exemption amount is zero" % Y)
        else:
            self.t("151(d)(1)", "exemption amount is $2,000")
        pct = D(0)
        if base_ex > 0:
            step = D(1250) if (status == "1(d)") else D(2500)
            excess = agi - app_amount
            if excess > 0:
                units = int((excess / step).to_integral_value(rounding="ROUND_CEILING"))
                pct = min(D(100), D(2 * units))
                self.t("151(d)(3)", "AGI %s exceeds applicable amount %s (%s) by %s: %d step(s) of %s, "
                                    "reduction %s%%" % (fmt(agi), fmt(app_amount), app_ref, fmt(excess),
                                                        units, fmt(step), fmt(pct)))
            else:
                self.t("151(d)(3)", "AGI does not exceed the applicable amount %s: no phaseout" % fmt(app_amount))
        ex_amt = base_ex * (D(100) - pct) / D(100)

        ex_total = D(0)
        parts = []

        def add_ex(label, allowed=True, zero_reason=None):
            nonlocal ex_total
            if allowed:
                amt = ex_amt
                if zero_reason:
                    amt = D(0)
                ex_total += amt
                parts.append("%s %s" % (label, fmt(amt)) + (" (%s)" % zero_reason if zero_reason else ""))

        add_ex("taxpayer", True, "151(d)(2): dependent of another taxpayer" if tp_amt_zero else None)
        spouse_ex = False
        if joint:
            add_ex("spouse %s (co-taxpayer on the joint return)" % spouse.name, True,
                   "151(d)(2): dependent of another taxpayer" if spouse.dep_other else None)
        elif married_a:
            if spouse and spouse.gross == 0 and not spouse.dep_other:
                spouse_ex = True
                add_ex("spouse %s (151(b))" % spouse.name)
            elif spouse:
                self.t("151(b)", "no exemption for spouse %s: %s" % (
                    spouse.name, "has gross income" if spouse.gross > 0 else "is a dependent of another taxpayer"))
        for n in self.deps:
            add_ex("dependent %s" % n)
        self.t("151", "exemptions: %s; total %s" % ("; ".join(parts), fmt(ex_total)))
        if tp.dep_other:
            pass

        # standard deduction or itemized
        if itemizing:
            ded = self.itemized
            if not in_18_25:
                excess = agi - app_amount
                if excess > 0:
                    r1 = excess * D("0.03")
                    r2 = ded * D("0.8")
                    red = min(r1, r2)
                    self.t("68(a)", "AGI exceeds applicable amount %s (%s): itemized deductions reduced by "
                                    "lesser of 3%% of excess (%s) and 80%% of itemized (%s) = %s" % (
                                        fmt(app_amount), app_ref, fmt(r1), fmt(r2), fmt(red)))
                    ded -= red
                else:
                    self.t("68(a)", "AGI does not exceed applicable amount: no reduction of itemized deductions")
            else:
                self.t("68(f)", "§68 does not apply to taxable year %d" % Y)
            self.t("63(a)", "taxpayer itemizes: deductions %s (standard deduction not available)" % fmt(ded))
        else:
            ded = self.standard_deduction(joint, surviving, hoh, married_73, spouse, spouse_ex, status,
                                          in_18_25)
        ti = agi - ded - ex_total
        if ti < 0:
            self.t("63", "taxable income = AGI %s - deductions %s - exemptions %s = %s, taken as 0" % (
                fmt(agi), fmt(ded), fmt(ex_total), fmt(ti)))
            ti = D(0)
        else:
            self.t("63(b)" if not itemizing else "63(a)",
                   "taxable income = AGI %s - %s %s - exemptions %s = %s" % (
                       fmt(agi), "itemized deductions" if itemizing else "standard deduction",
                       fmt(ded), fmt(ex_total), fmt(ti)))
        # rate
        tax = D(0)
        for i, (up, base, rate, low) in enumerate(table):
            if up is None or ti <= up:
                tax = base + rate * (ti - low) if ti > low else rate * ti
                if i == 0:
                    self.t(status + ROMAN[i], "%s%% of taxable income %s = %s" % (
                        fmt(rate * 100), fmt(ti), fmt(tax)))
                else:
                    self.t(status + ROMAN[i], "%s + %s%% of the excess of %s over %s = %s" % (
                        fmt(base), fmt(rate * 100), fmt(ti), fmt(low), fmt(tax)))
                break
        return tax

    def standard_deduction(self, joint, surviving, hoh, married_73, spouse, spouse_ex, status, in_18_25):
        tp = self.tp
        Y = self.Y
        zero = None
        if status == "1(d)":
            if tp.itemizes or (spouse and spouse.itemizes):
                zero = "63(c)(6)(A)"
        if tp.is_nra(Y):
            zero = "63(c)(6)(B)"
        if zero:
            self.t(zero, "standard deduction is zero")
            return D(0)
        c_amt = D(12000) if in_18_25 else D(3000)
        b_amt = D(18000) if in_18_25 else D(4400)
        if in_18_25:
            self.t("63(c)(7)", "taxable year %d: $12,000 substituted for $3,000 and $18,000 for $4,400" % Y)
        if joint:
            basic, ref = 2 * c_amt, "63(c)(2)(A)(i): 200%% of %s for a joint return" % fmt(c_amt)
        elif surviving:
            basic, ref = 2 * c_amt, "63(c)(2)(A)(ii): 200%% of %s for a surviving spouse" % fmt(c_amt)
        elif hoh:
            basic, ref = b_amt, "63(c)(2)(B): head of household"
        else:
            basic, ref = c_amt, "63(c)(2)(C): any other case"
        self.t(ref.split(":")[0], "basic standard deduction %s (%s)" % (fmt(basic), ref.split(": ", 1)[1]))
        if tp.dep_other:
            earned = money(tp.earned, "earned_income") if tp.earned is not None else tp.gross
            lim = max(D(500), D(250) + earned)
            if basic > lim:
                self.t("63(c)(5)", "taxpayer is a dependent of another: basic standard deduction limited to the "
                                   "greater of $500 and $250 + earned income %s = %s" % (fmt(earned), fmt(lim)))
                basic = lim
            else:
                self.t("63(c)(5)", "taxpayer is a dependent of another: limit %s does not reduce it" % fmt(lim))
        # additional amounts
        per = D(750) if (not married_73 and not surviving) else D(600)
        if per == 750:
            self.t("63(f)(3)", "taxpayer is not married and not a surviving spouse: additional amounts are $750")
        add = D(0)
        holders = [(tp, "taxpayer")]
        if joint and spouse:
            holders.append((spouse, "spouse (co-taxpayer on the joint return)"))
        elif spouse and spouse_ex:
            holders.append((spouse, "spouse (additional exemption allowable under 151(b))"))
        for p, label in holders:
            close = self.dec31
            if p.death and p.death < close:
                close = p.death
            a65 = self.attained(p, 65, self.dec31 if not (p.death and p.death < self.dec31) else p.death)
            if a65 is None:
                a65 = False
                self.t("63(f)(1)", "age of %s unknown: assumed under 65" % p.name)
            if a65:
                add += per
                self.t("63(f)(1)", "%s %s has attained age 65 before the close of the year: +%s" % (
                    label, p.name, fmt(per)))
            if p.blind:
                add += per
                self.t("63(f)(2)", "%s %s is blind: +%s" % (label, p.name, fmt(per)))
        self.t("63(c)(3)", "additional standard deduction %s" % fmt(add))
        total = basic + add
        self.t("63(c)(1)", "standard deduction = %s + %s = %s" % (fmt(basic), fmt(add), fmt(total)))
        return total

    # =====================================================================
    # employer excise tax (§3301, §3306)
    # =====================================================================
    def line_year_sum(self, pred, year, wage=False):
        tot = D(0)
        for ln in self.lines:
            if ln.year == year and pred(ln):
                tot += (self.wage[ln.idx] if wage else ln.amount) * ln.count
        return tot

    def ag_cash(self, y):
        return self.line_year_sum(lambda l: l.service == "agricultural" and l.medium == "cash"
                                  and l.ptype == "remuneration", y)

    def dom_cash(self, y):
        return self.line_year_sum(lambda l: l.service == "domestic" and l.medium == "cash"
                                  and l.ptype == "remuneration", y)

    def day_counts(self, y):
        return self.days.get(y, (0, 0))

    def employee_facts(self, ln):
        p = self.people.get(ln.employee) if ln.employee else None
        d = ln.d
        rel = d.get("employee_relation")
        if rel is None and p is not None:
            if p.relation == "child":
                rel = "child"
            elif p.relation == "parent":
                rel = "parent"
            elif any(m.involves(self.tpn) and m.involves(p.name) and m.active(ln.sdate)
                     for m in self.marriages):
                rel = "spouse"
        rel = str(rel or "none").lower()
        under21 = None
        if d.get("employee_age") is not None:
            under21 = int(d["employee_age"]) < 21
        elif d.get("employee_birth"):
            under21 = add_years(pdate(d["employee_birth"]), 21) > ln.sdate
        elif p is not None and p.birth:
            under21 = add_years(p.birth, 21) > ln.sdate
        if d.get("employee_committed_to_penal_institution") is not None:
            penal = truthy(d["employee_committed_to_penal_institution"])
        elif p is not None:
            penal = p.committed_on(ln.sdate)
        else:
            penal = False
        return rel, under21, penal, p

    def employment(self, ln):
        """-> (is_employment, section, reason)"""
        d = ln.d
        if not truthy(d.get("is_employee"), True):
            return False, "3306(c)", "service is not performed by an employee"
        if ln.location == "contiguous_country_with_agreement":
            return False, "3306(c)(B)", "service in a contiguous country with which the United States has an " \
                                        "unemployment-compensation agreement"
        rel, under21, penal, p = self.employee_facts(ln)
        kind = str(d.get("employer_kind", self.emp_kind)).lower()
        if ln.location == "outside_us":
            amer = truthy(d.get("american_employer"), self.emp_american)
            cit = truthy(d.get("employee_us_citizen"), False)
            if not (amer and cit):
                return False, "3306(c)(B)", "service outside the United States needs a U.S. citizen employed by " \
                                            "an American employer"
        if ln.service == "agricultural":
            y = ln.year
            c20 = self.ag_cash(y) >= 20000 or self.ag_cash(y - 1) >= 20000
            d5 = self.day_counts(y)[1] >= 10 or self.day_counts(y - 1)[1] >= 10
            if not (c20 or d5):
                return False, "3306(c)(1)(A)", "agricultural labor: employer paid under $20,000 cash " \
                                               "remuneration and did not employ 5+ on 10 days in different weeks"
            if truthy(d.get("alien_h2a")):
                return False, "3306(c)(1)(B)", "agricultural labor by an alien admitted under §§214(c) and 101(a)(15)(H)"
        if ln.service == "domestic":
            y = ln.year
            if not (self.dom_cash(y) >= 1000 or self.dom_cash(y - 1) >= 1000):
                return False, "3306(c)(2)", "domestic service: cash remuneration under $1,000 in the year and the " \
                                            "preceding year"
        if rel in ("parent", "spouse"):
            return False, "3306(c)(5)(A)", "service in the employ of the employee's son, daughter or spouse"
        if rel == "child":
            if under21 is None:
                raise InputError("%s: employee is the employer's child; give employee_age or a birth date to "
                                 "apply §3306(c)(5)(B)" % ln.label())
            if under21:
                return False, "3306(c)(5)(B)", "service by a child under 21 in the employ of his parent"
        if kind == "us_government":
            return False, "3306(c)(6)", "service in the employ of the United States Government"
        if kind == "state":
            return False, "3306(c)(7)", "service in the employ of a State or political subdivision"
        if kind == "school":
            if truthy(d.get("employee_is_student")) or truthy(d.get("employee_is_spouse_of_student")):
                return False, "3306(c)(10)(A)", "service for a school by an enrolled student or the student's spouse"
        if kind == "hospital":
            if truthy(d.get("employee_is_patient")):
                return False, "3306(c)(10)(B)", "service for a hospital by a patient"
        if kind == "foreign_government":
            return False, "3306(c)(11)", "service in the employ of a foreign government"
        if kind in ("hospital", "nurses_training_school") and truthy(d.get("employee_is_student_nurse")):
            return False, "3306(c)(13)", "service as a student nurse"
        if kind == "international_organization":
            return False, "3306(c)(16)", "service in the employ of an international organization"
        if penal:
            return False, "3306(c)(21)", "service performed by a person committed to a penal institution"
        return True, "3306(c)", "service of an employee within the United States" if ln.location == "us" \
            else "service abroad by a U.S. citizen employee of an American employer"

    def wage_exclusion(self, ln):
        d = ln.d
        if ln.ptype in ("disability_plan", "death_plan") and truthy(d.get("plan_generally"), True):
            return "3306(b)(2)", "payment under an employer plan for employees generally on account of %s" % (
                "sickness or accident disability" if ln.ptype == "disability_plan" else "death")
        if ln.ptype == "termination_payment":
            r = str(d.get("termination_reason", "")).lower()
            if r in ("death", "disability_retirement") and truthy(d.get("plan_generally"), True) \
                    and not truthy(d.get("would_have_been_paid_anyway")):
                return "3306(b)(10)", "payment upon/after termination because of %s under an employer plan" % r
        if ln.payee in ("survivor_or_estate", "survivor", "estate"):
            dy = d.get("employee_death_year")
            if dy is None and ln.employee and ln.employee in self.people and self.people[ln.employee].death:
                dy = self.people[ln.employee].death.year
            if dy is None:
                raise InputError("%s: payee is a survivor/estate: give employee_death_year" % ln.label())
            if ln.year > int(dy):
                return "3306(b)(15)", "payment to a survivor or estate after the calendar year in which the " \
                                      "employee died"
        if ln.medium == "other":
            if ln.service == "agricultural":
                return "3306(b)(11)", "remuneration for agricultural labor paid in a medium other than cash"
            if not truthy(ln.d.get("service_in_course_of_business"), True):
                return "3306(b)(7)", "non-cash remuneration for service not in the course of the employer's " \
                                     "trade or business"
        return None

    def compute_wages(self):
        self.wage = {}
        used = {}
        order = sorted(self.lines, key=lambda l: (l.year, l.date, l.idx))
        counts = {}
        for ln in order:
            key = (ln.employee if ln.employee else "#%d" % ln.idx, ln.year)
            if ln.employee:
                if counts.setdefault(ln.employee, ln.count) != ln.count:
                    raise InputError("employee %r appears with different counts" % ln.employee)
            emp, sec, why = self.employment(ln)
            if not emp:
                self.wage[ln.idx] = D(0)
                if ln.year in (self.Y, self.Y - 1):
                    self.t(sec, "%s, %d: %s each, %s: not employment, so not wages" % (
                        ln.label(), ln.year, fmt(ln.amount), why))
                continue
            ex = self.wage_exclusion(ln)
            if ex:
                self.wage[ln.idx] = D(0)
                if ln.year in (self.Y, self.Y - 1):
                    self.t(ex[0], "%s, %d: %s each excluded from wages (%s)" % (
                        ln.label(), ln.year, fmt(ln.amount), ex[1]))
                continue
            rem = D(7000) - used.get(key, D(0))
            w = max(D(0), min(ln.amount, rem))
            used[key] = used.get(key, D(0)) + w
            self.wage[ln.idx] = w
            if ln.year in (self.Y, self.Y - 1):
                capped = " (§3306(b)(1): remuneration over $7,000 per employee per year excluded)" \
                    if w < ln.amount else ""
                self.t("3306(b)", "%s, %d: employment (%s); remuneration %s each, wages %s each%s, %s in all" % (
                    ln.label(), ln.year, sec, fmt(ln.amount), fmt(w), capped, fmt(w * ln.count)))

    def employer_tax(self):
        Y = self.Y
        self.t("3301", "employer excise tax for calendar year %d" % Y)
        if not self.lines:
            self.t("3306(a)", "no wages paid by %s: not an employer, no tax" % self.tpn)
            return D(0)
        self.compute_wages()
        nd = lambda y: self.line_year_sum(lambda l: l.service != "domestic", y, wage=True)
        agw = lambda y: self.line_year_sum(lambda l: l.service == "agricultural", y, wage=True)
        dcw = lambda y: self.line_year_sum(lambda l: l.service == "domestic" and l.medium == "cash", y, wage=True)
        e1 = nd(Y) >= 1500 or nd(Y - 1) >= 1500 or self.day_counts(Y)[0] >= 10 or self.day_counts(Y - 1)[0] >= 10
        self.t("3306(a)(1)", "wages paid (domestic service excluded): %d: %s, %d: %s; days with an employee %d/%d: %s" % (
            Y, fmt(nd(Y)), Y - 1, fmt(nd(Y - 1)), self.day_counts(Y)[0], self.day_counts(Y - 1)[0],
            "employer (wages of $1,500 or more or 10 days)" if e1 else "not an employer under (1)"))
        e2 = agw(Y) >= 20000 or agw(Y - 1) >= 20000 or self.day_counts(Y)[1] >= 10 or self.day_counts(Y - 1)[1] >= 10
        if agw(Y) or agw(Y - 1) or any(self.day_counts(y)[1] for y in (Y, Y - 1)):
            self.t("3306(a)(2)", "agricultural labor: wages %d: %s, %d: %s: %s" % (
                Y, fmt(agw(Y)), Y - 1, fmt(agw(Y - 1)),
                "employer for agricultural labor" if e2 else "not an employer under (2)"))
        e3 = dcw(Y) >= 1000 or dcw(Y - 1) >= 1000
        if dcw(Y) or dcw(Y - 1) or any(l.service == "domestic" for l in self.lines):
            self.t("3306(a)(3)", "domestic service cash wages %d: %s, %d: %s: %s" % (
                Y, fmt(dcw(Y)), Y - 1, fmt(dcw(Y - 1)),
                "employer for domestic service" if e3 else "not an employer under (3)"))
        general = e1 or e2
        total = D(0)
        for ln in self.lines:
            if ln.year != Y:
                continue
            w = self.wage[ln.idx] * ln.count
            if w == 0:
                continue
            if general or (e3 and ln.service == "domestic"):
                total += w
            else:
                self.t("3306(a)(4)", "%s: wages %s not taxed: not an employer for this kind of service" % (
                    ln.label(), fmt(w)))
        self.t("3306(b)", "total wages paid in %d with respect to employment, counted for the tax: %s" % (
            Y, fmt(total)))
        tax = total * D("0.06")
        self.t("3301", "6%% of total wages %s = %s" % (fmt(total), fmt(tax)))
        return tax

    # =====================================================================
    def run(self):
        total = D(0)
        if "income" in self.include:
            total += self.income_tax()
        if "employer" in self.include:
            total += self.employer_tax()
        rounded = int(total.quantize(D("1"), rounding=ROUND_HALF_UP))
        self.t("total", "tax %s rounded to whole dollars" % fmt(total))
        print("= %d" % rounded)
        return rounded


def main(argv):
    if len(argv) != 2:
        print("usage: tax.py <case.json>", file=sys.stderr)
        return 2
    try:
        with open(argv[1]) as fh:
            case = json.load(fh)
        Model(case).run()
    except InputError as e:
        print("input error: %s" % e, file=sys.stderr)
        return 2
    except json.JSONDecodeError as e:
        print("input error: not valid JSON: %s" % e, file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
