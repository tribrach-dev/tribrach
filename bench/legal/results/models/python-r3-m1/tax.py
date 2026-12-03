#!/usr/bin/env python3
"""Tax model of the statutes in ../statute.md (sections 1, 2, 63, 68, 151, 152,
3301, 3306, 7703).  Usage:  python3 tax.py case.json

Prints one trace line per step (naming the subsection applied) and a last line
"= <tax in whole dollars>".  See INPUT.md for the input format.

All arithmetic is exact (fractions); only the final total is rounded
(to the nearest whole dollar, halves up).
"""
import json
import math
import re
import sys
from datetime import date, timedelta
from fractions import Fraction as F


class CaseError(Exception):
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


def pdate(v):
    """Parse a date. Accepts 'YYYY-MM-DD', 'YYYY-MM', 'YYYY' (-> first day),
    'Feb 3rd, 1992', '3 February 1992', 'M/D/YYYY'."""
    if v is None or v == "":
        return None
    if isinstance(v, date):
        return v
    s = str(v).strip()
    try:
        m = re.fullmatch(r"(\d{4})-(\d{1,2})-(\d{1,2})", s)
        if m:
            return date(int(m[1]), int(m[2]), int(m[3]))
        m = re.fullmatch(r"(\d{4})-(\d{1,2})", s)
        if m:
            return date(int(m[1]), int(m[2]), 1)
        m = re.fullmatch(r"(\d{4})", s)
        if m:
            return date(int(m[1]), 1, 1)
        m = re.fullmatch(r"(\d{1,2})/(\d{1,2})/(\d{4})", s)
        if m:
            return date(int(m[3]), int(m[1]), int(m[2]))
        m = re.fullmatch(r"([A-Za-z]+)\.?\s+(\d{1,2})(?:st|nd|rd|th)?,?\s+(\d{4})", s)
        if m and m[1].lower() in MONTHS:
            return date(int(m[3]), MONTHS[m[1].lower()], int(m[2]))
        m = re.fullmatch(r"(\d{1,2})(?:st|nd|rd|th)?\s+([A-Za-z]+)\.?,?\s+(\d{4})", s)
        if m and m[2].lower() in MONTHS:
            return date(int(m[3]), MONTHS[m[2].lower()], int(m[1]))
    except ValueError:
        pass
    raise CaseError("cannot parse date %r (use YYYY-MM-DD)" % (v,))


def money(v, default=0):
    if v is None:
        return F(default)
    if isinstance(v, bool):
        raise CaseError("expected a number, got %r" % (v,))
    if isinstance(v, (int, float)):
        return F(str(v))
    try:
        return F(str(v).replace("$", "").replace(",", "").strip())
    except (ValueError, ZeroDivisionError):
        raise CaseError("cannot parse amount %r" % (v,))


def fmt(x):
    x = F(x)
    if x.denominator == 1:
        return "${:,}".format(x.numerator)
    s = "{:,.4f}".format(float(x)).rstrip("0")
    if len(s.split(".")[1]) < 2:
        s += "0" * (2 - len(s.split(".")[1]))
    return "$" + s


def pg(x):
    return "%g" % float(x)


def ceil_div(a, b):
    return -((-F(a)) // F(b))


def rnd(x):
    """Round to whole dollars, halves up."""
    x = F(x)
    return int(math.floor(x + F(1, 2)))


def tobool(v, default=False):
    if v is None:
        return default
    if isinstance(v, str):
        return v.strip().lower() in ("true", "yes", "y", "1")
    return bool(v)


def periods(v):
    """Normalise a bool / list-of-[start,end] value.
    Returns True/False or list of (start,end) with end possibly None."""
    if v is None or v is False:
        return False
    if v is True:
        return True
    if isinstance(v, list):
        out = []
        for it in v:
            if isinstance(it, dict):
                a, b = it.get("start") or it.get("from"), it.get("end") or it.get("to")
            else:
                a, b = it[0], (it[1] if len(it) > 1 else None)
            out.append((pdate(a) or date.min, pdate(b) or date.max))
        return out
    return tobool(v)


def flag_on(v, d, year=None):
    """Is a flag (bool or periods) true on date d?  With only a year known the
    flag must hold during the entire year."""
    v = periods(v)
    if v is True or v is False:
        return v
    if d is not None:
        return any(a <= d <= b for a, b in v)
    if year is None:
        return False
    return any(a <= date(year, 1, 1) and date(year, 12, 31) <= b for a, b in v)


def days_overlap(v, lo, hi):
    """Number of days in [lo,hi] covered by flag v."""
    v = periods(v)
    total = (hi - lo).days + 1
    if v is True:
        return total
    if v is False or total <= 0:
        return 0
    covered = set()
    for a, b in v:
        s, e = max(a, lo), min(b, hi)
        d = s
        while d <= e:
            covered.add(d)
            d += timedelta(days=1)
    return len(covered)


REL_ALIASES = {
    "son": "child", "daughter": "child", "child": "child", "adopted_child": "child",
    "adopted_son": "child", "adopted_daughter": "child",
    "grandchild": "descendant_of_child", "grandson": "descendant_of_child",
    "granddaughter": "descendant_of_child", "great_grandchild": "descendant_of_child",
    "descendant_of_child": "descendant_of_child", "descendant": "descendant_of_child",
    "stepchild": "stepchild", "stepson": "stepchild", "stepdaughter": "stepchild",
    "brother": "sibling", "sister": "sibling", "sibling": "sibling",
    "half_brother": "sibling", "half_sister": "sibling",
    "stepbrother": "stepsibling", "stepsister": "stepsibling", "stepsibling": "stepsibling",
    "nephew": "niece_nephew", "niece": "niece_nephew", "niece_nephew": "niece_nephew",
    "descendant_of_sibling": "descendant_of_sibling",
    "descendant_of_stepsibling": "descendant_of_stepsibling",
    "father": "parent", "mother": "parent", "parent": "parent",
    "grandfather": "ancestor", "grandmother": "ancestor", "grandparent": "ancestor",
    "ancestor": "ancestor", "great_grandparent": "ancestor",
    "stepfather": "stepparent", "stepmother": "stepparent", "stepparent": "stepparent",
    "uncle": "aunt_uncle", "aunt": "aunt_uncle", "aunt_uncle": "aunt_uncle",
    "son_in_law": "in_law", "daughter_in_law": "in_law", "father_in_law": "in_law",
    "mother_in_law": "in_law", "brother_in_law": "in_law", "sister_in_law": "in_law",
    "in_law": "in_law",
    "other": "other", "none": "other", "household_member": "other", "cousin": "other",
    "friend": "other", "unrelated": "other", "spouse": "other", "foster_child": "other",
    "": "other",
}
# (is relationship of 152(c)(2) ; letter of 152(d)(2) or None)
REL_CAPS = {
    "child": (True, "A"), "descendant_of_child": (True, "A"),
    "sibling": (True, "B"), "stepsibling": (True, "B"),
    "niece_nephew": (True, "E"), "descendant_of_sibling": (True, None),
    "descendant_of_stepsibling": (True, None),
    "parent": (False, "C"), "ancestor": (False, "C"),
    "stepparent": (False, "D"), "aunt_uncle": (False, "F"),
    "in_law": (False, "G"), "stepchild": (False, None), "other": (False, None),
}


def relkey(s):
    k = re.sub(r"[\s\-]+", "_", str(s or "").strip().lower())
    if k not in REL_ALIASES:
        raise CaseError("unknown relationship %r; allowed: %s" % (
            s, ", ".join(sorted(set(REL_ALIASES)))))
    return REL_ALIASES[k]


# --------------------------------------------------------------------------
# rate tables of section 1:  (upper limit, base tax, rate, lower limit, label)
# --------------------------------------------------------------------------
INF = None
TABLES = {
    "a": ("1(a)", "married individuals filing jointly / surviving spouses", [
        (36900, F(0), F(15, 100), 0, "(i)"),
        (89150, F(5535), F(28, 100), 36900, "(ii)"),
        (140000, F(20165), F(31, 100), 89150, "(iii)"),
        (250000, F("35928.5"), F(36, 100), 140000, "(iv)"),
        (INF, F("75528.5"), F("0.396"), 250000, "(v)")]),
    "b": ("1(b)", "heads of households", [
        (29600, F(0), F(15, 100), 0, "(i)"),
        (76400, F(4440), F(28, 100), 29600, "(ii)"),
        (127500, F(17544), F(31, 100), 76400, "(iii)"),
        (250000, F(33385), F(36, 100), 127500, "(iv)"),
        (INF, F(77485), F("0.396"), 250000, "(v)")]),
    "c": ("1(c)", "unmarried individuals", [
        (22100, F(0), F(15, 100), 0, "(i)"),
        (53500, F(3315), F(28, 100), 22100, "(ii)"),
        (115000, F(12107), F(31, 100), 53500, "(iii)"),
        (250000, F(31172), F(36, 100), 115000, "(iv)"),
        (INF, F(79772), F("0.396"), 250000, "(v)")]),
    "d": ("1(d)", "married individuals filing separate returns", [
        (18450, F(0), F(15, 100), 0, "(i)"),
        (44575, F("2767.5"), F(28, 100), 18450, "(ii)"),
        (70000, F("10082.5"), F(31, 100), 44575, "(iii)"),
        (125000, F("17964.25"), F(36, 100), 70000, "(iv)"),
        (INF, F("37764.25"), F("0.396"), 125000, "(v)")]),
}

KNOWN_TOP = {"description", "question", "taxable_year", "year", "taxpayer", "people",
             "marriages", "joint_return", "adjusted_gross_income", "gross_income",
             "deductions", "itemized_deductions", "deductions_for_agi", "employer", "tax",
             "comment", "notes"}


class Model:
    def __init__(self, case):
        self.case = case
        self.lines = []
        self.cache = {}

    # ------------------------------------------------------------------ trace
    def T(self, sec, msg):
        line = "[§%s] %s" % (sec, msg)
        self.lines.append(line)
        print(line)

    # ------------------------------------------------------------------ setup
    def setup(self):
        c = self.case
        for k in c:
            if k not in KNOWN_TOP:
                self.T("input", "WARNING: unknown top-level key %r ignored" % k)
        y = c.get("taxable_year", c.get("year"))
        if y is None:
            raise CaseError("'taxable_year' is required")
        self.Y = int(y)
        self.jan1, self.dec31 = date(self.Y, 1, 1), date(self.Y, 12, 31)
        self.ndays = (self.dec31 - self.jan1).days + 1
        tp = dict(c.get("taxpayer") or {})
        tp.setdefault("name", "Taxpayer")
        if "gross_income" in c and "gross_income" not in tp:
            tp["gross_income"] = c["gross_income"]
        self.tp = self.norm_person(tp)
        self.people = {}
        for p in c.get("people") or []:
            p = self.norm_person(dict(p))
            if p["name"] in self.people or p["name"] == self.tp["name"]:
                raise CaseError("duplicate person name %r" % p["name"])
            self.people[p["name"]] = p
        self.marriages = []
        for m in c.get("marriages") or []:
            nm = m.get("spouse")
            if nm is None and m.get("spouses"):
                others = [s for s in m["spouses"] if s != self.tp["name"]]
                if len(others) != 1:
                    raise CaseError("marriage 'spouses' must name the taxpayer and one other person")
                nm = others[0]
            if nm is None:
                # spouse not named in the case: use a placeholder person "Spouse"
                nm = "Spouse"
                self.T("7703", "spouse not named: placeholder person %r used" % nm)
            if nm == self.tp["name"]:
                raise CaseError("a person cannot marry themselves")
            if nm not in self.people:
                self.people[nm] = self.norm_person({"name": nm})
            self.marriages.append({
                "spouse": nm,
                "start": pdate(m.get("date") or m.get("start") or m.get("married")),
                "divorce": pdate(m.get("divorce_date") or m.get("end_date") or m.get("annulment_date")),
                "separated": pdate(m.get("legal_separation_date") or m.get("separated")),
            })
        self.want_joint = tobool(c.get("joint_return"))

    def norm_person(self, p):
        p = dict(p)
        p["name"] = str(p.get("name", "?"))
        p["birth"] = pdate(p.get("birth_date") or p.get("birth"))
        p["death"] = pdate(p.get("death_date") or p.get("death") or p.get("died"))
        p["income"] = money(p.get("gross_income", p.get("income")))
        p["has_gross_income_key"] = ("gross_income" in p) or ("income" in p)
        p["rel"] = relkey(p.get("relationship"))
        if p.get("relationship_to_spouse") is None:
            p["rel_sp"] = p["rel"] if p["rel"] in ("child", "descendant_of_child", "other") else "other"
        else:
            p["rel_sp"] = relkey(p["relationship_to_spouse"])
        return p

    def nra(self, p, year):
        v = p.get("nonresident_alien")
        if isinstance(v, list):
            return year in [int(x) for x in v]
        return tobool(v)

    def age_end(self, p):
        """age at the end of the taxable year (None if unknown)"""
        if p.get("age_at_year_end") is not None:
            return int(p["age_at_year_end"])
        if p["birth"] is None:
            return None
        b, d = p["birth"], self.dec31
        return d.year - b.year - ((d.month, d.day) < (b.month, b.day))

    def attained_65(self, p):
        if p.get("age_65_or_older") is not None:
            return tobool(p["age_65_or_older"])
        a = self.age_end(p)
        if p["birth"] is None and a is None:
            return False
        if p["death"] is not None and p["death"] <= self.dec31 and p["birth"] is not None:
            d = p["death"]
            b = p["birth"]
            a = d.year - b.year - ((d.month, d.day) < (b.month, b.day))
        return a >= 65

    # ------------------------------------------------------------- abode
    def abode(self, p, key="abode"):
        """(days in taxable year at taxpayer's household, whole-year?)"""
        v = p.get(key)
        if v is None and key != "abode":
            v = p.get("abode")
        v = periods(v)
        if v is True:
            return self.ndays, True
        if v is False:
            return 0, False
        days = days_overlap(v, self.jan1, self.dec31)
        lo = max(self.jan1, p["birth"]) if p["birth"] else self.jan1
        hi = min(self.dec31, p["death"]) if p["death"] else self.dec31
        whole = days_overlap(v, lo, hi) == (hi - lo).days + 1 and hi >= lo
        return days, whole

    def exists(self, p):
        if p["birth"] is not None and p["birth"] > self.dec31:
            return False
        if p["death"] is not None and p["death"] < self.jan1:
            return False
        return True

    # ------------------------------------------------------------- marriage
    def m_active(self, m, d):
        sp = self.people[m["spouse"]]
        if m["start"] is not None and m["start"] > d:
            return False
        if m["divorce"] is not None and m["divorce"] <= d:
            return False
        if sp["death"] is not None and sp["death"] < d:
            return False
        return True

    def m_separated(self, m, d):
        return m["separated"] is not None and m["separated"] <= d

    # ===================================================================
    # Section 7703: marital status
    # ===================================================================
    def marital_status(self):
        Y = self.Y
        found = None
        for m in self.marriages:
            sp = self.people[m["spouse"]]
            if sp["death"] and self.jan1 <= sp["death"] <= self.dec31 and self.m_active(m, sp["death"]):
                when, why = sp["death"], "spouse %s died during the taxable year (%s): status fixed at time of death" % (sp["name"], sp["death"])
            elif self.m_active(m, self.dec31):
                when, why = self.dec31, "status determined at the close of the taxable year"
            else:
                continue
            if self.m_separated(m, when):
                self.T("7703(a)(2)", "%s is legally separated from %s under a decree of divorce or separate maintenance: not considered married" % (self.tp["name"], sp["name"]))
                continue
            found = (m, sp, when, why)
            break
        if found is None:
            self.T("7703(a)(1)", "%s is not married (no marriage subsisting at the relevant time)" % self.tp["name"])
            self.married, self.spouse, self.marriage = False, None, None
            self.spouse_pre_7703b = None
            return
        m, sp, when, why = found
        self.T("7703(a)(1)", "%s is married to %s: %s" % (self.tp["name"], sp["name"], why))
        self.married, self.spouse, self.marriage = True, sp, m
        self.spouse_pre_7703b = sp
        self.spouse_death_in_year = bool(sp["death"] and self.jan1 <= sp["death"] <= self.dec31)

    def apply_7703b(self, deps):
        """7703(b): certain married individuals living apart."""
        if not self.married:
            return
        tp = self.tp
        if self.want_joint:
            return
        if not tobool(tp.get("spouse_not_in_household_last_6_months")):
            return
        share = F(str(tp.get("household_cost_share", 1)))
        cands = [d for d in deps if d["p"]["rel"] in ("child",) or d["p"]["rel"] == "stepchild"]
        for d in cands:
            days, _ = self.abode(d["p"])
            if days * 2 > self.ndays and share > F(1, 2):
                self.T("7703(b)", "%s files a separate return, maintains a household (furnishes %s of its cost) that is for more than half the year the abode of %s, a child for whom a §151 deduction is allowed, and the spouse is not a member of the household in the last 6 months: %s is not considered married" % (tp["name"], share, d["p"]["name"], tp["name"]))
                self.married = False
                self.spouse = None
                self.marriage = None
                return
        self.T("7703(b)", "conditions for treating a married individual living apart as unmarried are not all met")

    # ===================================================================
    # Section 152: dependents
    # ===================================================================
    def evaluate_dependent(self, p, claimant):
        key = (p["name"], claimant)
        if key in self.cache:
            return self.cache[key]
        res = self._eval_dep(p, claimant)
        self.cache[key] = res
        return res

    def _qc_tests(self, p, claimant):
        """Failures of the qualifying-child tests of 152(c) for `p` with respect to
        `claimant` ('taxpayer' or 'spouse').  Returns (failures, abode days, whole-year
        abode, age, 152(d)(2) letter of the relationship)."""
        c = self.tp if claimant == "taxpayer" else self.spouse
        rel = p["rel"] if claimant == "taxpayer" else p["rel_sp"]
        qc_rel, qr_letter = REL_CAPS[rel]
        # abode is measured against the household of the person who claims: for the
        # spouse of a joint filer use 'abode_with_spouse' (default: same as 'abode')
        days, whole = self.abode(p, "abode" if claimant == "taxpayer" else "abode_with_spouse")
        qc_fail = []
        if not qc_rel:
            qc_fail.append("(c)(2) relationship (%s) not a child/sibling relationship" % rel)
        if not days * 2 > self.ndays:
            qc_fail.append("(c)(1)(B) abode with taxpayer only %d of %d days (needs more than half)" % (days, self.ndays))
        age = self.age_end(p)
        if age is not None:
            if age >= 25:
                qc_fail.append("(c)(3) age %d at end of year is not less than 25" % age)
            cbd = c["birth"]
            if p["birth"] is not None and cbd is not None and not p["birth"] > cbd:
                qc_fail.append("(c)(3) not younger than the taxpayer")
        if tobool(p.get("joint_return_filed")) and not tobool(p.get("joint_return_only_for_refund")):
            qc_fail.append("(c)(1)(E) filed a joint return with spouse")
        return qc_fail, days, whole, age, qr_letter

    def _other_taxpayer_qc(self, p, claimant):
        """Is p a qualifying child of the other spouse (an 'other taxpayer', 152(d)(1)(D))?"""
        other = self.spouse_pre_7703b
        if other is None or p is other or not self.exists(other):
            return None
        if claimant == "taxpayer":
            oclaim = "spouse"
        else:
            oclaim = "taxpayer"
            other = self.tp
        if tobool(other.get("dependent_of_another")):
            return None
        if p["name"] == other["name"]:
            return None
        fail, _, _, _, _ = self._qc_tests(p, oclaim)
        return other["name"] if not fail else None

    def _eval_dep(self, p, claimant):
        c = self.tp if claimant == "taxpayer" else self.spouse
        cname = c["name"]
        rel = p["rel"] if claimant == "taxpayer" else p["rel_sp"]
        res = {"p": p, "ok": False, "qc": False, "qr": False, "only_H": False, "claimant": claimant}
        nm = p["name"]
        if not self.exists(p):
            self.T("152(a)", "%s was not alive during the taxable year: not a dependent of %s" % (nm, cname))
            return res
        if tobool(c.get("dependent_of_another")):
            self.T("152(b)(1)", "%s is a dependent of another taxpayer, so is treated as having no dependents" % cname)
            return res
        # ---- qualifying child 152(c)
        qc_fail, days, whole, age, qr_letter = self._qc_tests(p, claimant)
        if age is None:
            self.T("152(c)(3)", "ASSUMED: no birth date/age for %s, age requirements treated as met" % nm)
        jr = tobool(p.get("joint_return_filed"))
        if not qc_fail:
            res["qc"] = True
            self.T("152(c)", "%s is a qualifying child of %s (relationship %s, abode %d/%d days, age %s)" % (nm, cname, rel, days, self.ndays, age if age is not None else "unknown"))
        else:
            self.T("152(c)", "%s is not a qualifying child of %s: %s" % (nm, cname, "; ".join(qc_fail)))
        # ---- qualifying relative 152(d)
        if not res["qc"]:
            qr_fail = []
            rel_ok = qr_letter is not None
            how = ("(d)(2)(%s)" % qr_letter) if rel_ok else None
            H = False
            if not rel_ok:
                was_spouse = any(
                    m["spouse"] == nm and (m["start"] is None or m["start"] <= self.dec31)
                    and (m["divorce"] is None or m["divorce"] > self.jan1)
                    and (p["death"] is None or p["death"] >= self.jan1)
                    for m in self.marriages)
                if claimant == "spouse" and nm == self.tp["name"]:
                    was_spouse = True
                if was_spouse:
                    qr_fail.append("(d)(2)(H) excludes a person who was the taxpayer's spouse during the year")
                elif not whole:
                    qr_fail.append("(d)(2)(H) not a member of taxpayer's household for the whole taxable year")
                else:
                    H = True
                    how = "(d)(2)(H)"
            if not rel_ok and not H and not qr_fail:
                qr_fail.append("no relationship of (d)(2)")
            if p["income"] != 0:
                qr_fail.append("(d)(1)(B) has income %s for the calendar year" % fmt(p["income"]))
            if tobool(p.get("qualifying_child_of_other_taxpayer")):
                qr_fail.append("(d)(1)(D) is a qualifying child of another taxpayer")
            else:
                oq = self._other_taxpayer_qc(p, claimant)
                if oq:
                    qr_fail.append("(d)(1)(D) is a qualifying child of another taxpayer (%s, the spouse)" % oq)
            if not qr_fail:
                res["qr"] = True
                res["only_H"] = (not rel_ok) and H
                self.T("152(d)", "%s is a qualifying relative of %s via %s" % (nm, cname, how))
            else:
                self.T("152(d)", "%s is not a qualifying relative of %s: %s" % (nm, cname, "; ".join(qr_fail)))
        if not (res["qc"] or res["qr"]):
            return res
        if jr:
            self.T("152(b)(2)", "%s made a joint return with their spouse: not treated as a dependent of %s" % (nm, cname))
            res["qc"] = res["qr"] = False
            return res
        res["ok"] = True
        self.T("152(a)", "%s is a dependent of %s (%s)" % (nm, cname, "qualifying child" if res["qc"] else "qualifying relative"))
        return res

    def dependents_of(self, claimant):
        out = []
        for p in self.people.values():
            if claimant == "spouse" and p is self.spouse:
                continue
            if self.spouse is not None and p is self.spouse:
                continue
            r = self.evaluate_dependent(p, claimant)
            if r["ok"]:
                out.append(r)
        return out

    # ===================================================================
    # Section 2: surviving spouse, head of household
    # ===================================================================
    def household_maintained(self, who):
        share = F(str(self.tp.get("household_cost_share", 1)))
        ok = share > F(1, 2)
        if "household_cost_share" not in self.tp:
            self.T("2", "ASSUMED: %s furnishes over half the cost of maintaining the household (no 'household_cost_share' given)" % who)
        return ok

    def surviving_spouse(self, deps):
        Y = self.Y
        if self.married:
            self.T("2(a)", "%s is married, so is not a surviving spouse" % self.tp["name"])
            return False
        for m in self.marriages:
            sp = self.people[m["spouse"]]
            d = sp["death"]
            if d is None or d.year not in (Y - 1, Y - 2):
                continue
            if not self.m_active(m, d):
                continue
            self.T("2(a)(1)(A)", "spouse %s died on %s, within the two years immediately preceding %d" % (sp["name"], d, Y))
            remarried = [m2 for m2 in self.marriages if m2 is not m and m2["start"] is not None
                         and m2["start"] > d and m2["start"] <= self.dec31]
            if remarried:
                self.T("2(a)(2)(A)", "taxpayer remarried (to %s) before the close of the taxable year: not a surviving spouse" % remarried[0]["spouse"])
                continue
            dy = d.year
            if self.m_separated(m, d):
                self.T("2(a)(2)(B)", "legally separated at death (7703(a)(2)): a joint return could not have been made for %d" % dy)
                continue
            if self.nra(self.tp, dy) or self.nra(sp, dy):
                self.T("2(a)(2)(B)", "a spouse was a nonresident alien in %d: no joint return could have been made" % dy)
                continue
            self.T("2(a)(2)(B)", "a joint return could have been made for %d (year of death)" % dy)
            ok = False
            for r in deps:
                q = r["p"]
                if q["rel"] in ("child", "stepchild"):
                    _, whole = self.abode(q)
                    if whole and self.household_maintained("taxpayer"):
                        self.T("2(a)(1)(B)", "taxpayer maintains a household that is for the taxable year the principal abode of %s, a son/daughter/stepchild who is a dependent for whom a §151 deduction is allowed" % q["name"])
                        ok = True
                        break
            if ok:
                self.T("2(a)", "%s is a surviving spouse" % self.tp["name"])
                return True
            self.T("2(a)(1)(B)", "no dependent son/stepson/daughter/stepdaughter lives in a household maintained by the taxpayer for the taxable year")
        self.T("2(a)", "%s is not a surviving spouse" % self.tp["name"])
        return False

    def head_of_household(self, deps, is_ss):
        tp = self.tp
        # 2(b)(2): determination of status
        married = self.married
        if married and self.spouse is not None:
            if self.nra(self.spouse, self.Y):
                self.T("2(b)(2)(B)", "spouse is a nonresident alien: taxpayer considered not married")
                married = False
        if married:
            self.T("2(b)(1)", "taxpayer is married at the close of the taxable year: not a head of household")
            return False
        if is_ss:
            self.T("2(b)(1)", "taxpayer is a surviving spouse: not a head of household")
            return False
        if self.nra(tp, self.Y):
            self.T("2(b)(3)(A)", "taxpayer is a nonresident alien: not a head of household")
            return False
        cands = [r for r in deps if self.abode(r["p"])[0] * 2 > self.ndays
                 or (r["p"]["rel"] == "parent" and r["qr"])]
        maintained = self.household_maintained("taxpayer") if cands else False
        if cands and not maintained:
            self.T("2(b)(1)", "taxpayer does not furnish over half the cost of maintaining the household")
        elif cands:
            for r in deps:
                q = r["p"]
                days, _ = self.abode(q)
                if days * 2 <= self.ndays:
                    continue
                if r["qc"]:
                    if tobool(q.get("married")) and tobool(q.get("joint_return_filed")):
                        self.T("2(b)(1)(A)(i)", "%s is married and made a joint return: excluded" % q["name"])
                        continue
                    self.T("2(b)(1)(A)(i)", "taxpayer maintains a household that is for more than half the year the principal abode of %s, a qualifying child: head of household" % q["name"])
                    return True
                if r["only_H"]:
                    self.T("2(b)(3)(B)", "%s is a dependent only by reason of 152(d)(2)(H): cannot make taxpayer a head of household" % q["name"])
                    continue
                self.T("2(b)(1)(A)(ii)", "taxpayer maintains a household that is for more than half the year the principal abode of %s, a dependent for whom a §151 deduction is allowed: head of household" % q["name"])
                return True
            for r in deps:
                q = r["p"]
                if q["rel"] == "parent" and r["qr"]:
                    _, whole = self.abode(q, "maintained_household_abode")
                    if whole:
                        self.T("2(b)(1)(B)", "taxpayer maintains a household that is the principal abode of %s (father/mother) for the taxable year and is entitled to a §151 deduction for them: head of household" % q["name"])
                        return True
        self.T("2(b)", "%s is not a head of household" % tp["name"])
        return False

    # ===================================================================
    # Income tax
    # ===================================================================
    def income_tax(self):
        tp, Y = self.tp, self.Y
        ttype = str(tp.get("type", "individual")).lower()
        self.marital_status()
        # dependents of the taxpayer (and, on a joint return, of the spouse)
        self.spouse = self.spouse_pre_7703b if self.married else None
        deps = self.dependents_of("taxpayer")
        self.apply_7703b(deps)
        spouse = self.spouse
        # joint return
        joint = False
        if self.want_joint:
            if not self.married:
                self.T("1", "ignored 'joint_return': %s is not married" % tp["name"])
            elif self.nra(tp, Y) or self.nra(spouse, Y):
                self.T("2(a)(2)(B)", "no joint return may be made when either spouse is a nonresident alien: treated as a separate return")
            else:
                joint = True
        self.joint = joint
        if joint:
            self.T("1(a)(1)", "%s and %s make a single return jointly" % (tp["name"], spouse["name"]))
            sdeps = self.dependents_of("spouse")
            names = {r["p"]["name"] for r in deps}
            for r in sdeps:
                if r["p"]["name"] not in names:
                    deps.append(r)
                    names.add(r["p"]["name"])
        # status
        ss = self.surviving_spouse(deps)
        hoh = False if ss else self.head_of_household(deps, ss)
        if self.married and joint:
            status = "a"
        elif ss:
            status = "a"
        elif hoh:
            status = "b"
        elif self.married:
            status = "d"
        else:
            status = "c"
        self.status = status
        self.ss, self.hoh = ss, hoh
        sec, label, rows = TABLES[status]
        self.T(sec, "filing status: %s" % label)
        if ttype != "individual":
            self.T("1", "taxpayer is a %s, not an individual: section 1 imposes no tax on it" % ttype)
            return F(0)

        # ---- AGI
        def ded_lists():
            above = F(0)
            item = F(0)
            for d in self.case.get("deductions") or []:
                typ = str(d.get("type", "itemized")).lower()
                amt = money(d.get("amount"))
                if typ in ("above_the_line", "agi", "for_agi", "above-the-line", "63(d)(1)"):
                    above += amt
                elif typ in ("itemized", "from_agi"):
                    item += amt
                else:
                    raise CaseError("deduction type must be 'itemized' or 'above_the_line', got %r" % typ)
            above += money(self.case.get("deductions_for_agi")) + money(tp.get("deductions_for_agi"))
            item += money(self.case.get("itemized_deductions"))
            return above, item
        above, item = ded_lists()
        gross = tp["income"]
        if joint:
            gross += spouse["income"]
        if self.case.get("adjusted_gross_income") is not None:
            agi = money(self.case["adjusted_gross_income"])
            self.T("63(b)", "adjusted gross income given: %s" % fmt(agi))
        else:
            agi = gross - above
            self.T("63(a)", "gross income %s%s; deductions allowable in arriving at AGI %s (63(d)(1)); adjusted gross income %s" % (
                fmt(gross), " (joint: %s + %s)" % (fmt(tp["income"]), fmt(spouse["income"])) if joint else "", fmt(above), fmt(agi)))
        self.agi = agi

        # ---- 68(b) applicable amount
        if status == "a":
            app, why = F(300000), "68(b)(1)(A) joint return or surviving spouse"
        elif status == "b":
            app, why = F(275000), "68(b)(1)(B) head of household"
        elif status == "d":
            app, why = F(150000), "68(b)(1)(D) married filing separately (1/2 of the joint amount)"
        else:
            app, why = F(250000), "68(b)(1)(C) unmarried"
        self.app = app
        self.T("68(b)", "applicable amount %s (%s)" % (fmt(app), why))

        # ---- itemizing?
        itemize = tobool(tp.get("itemizes"))
        spouse_itemizes = spouse is not None and tobool(spouse.get("itemizes"))

        # ---- exemptions (section 151)
        exemptions, ex_amt, n_ex = self.exemptions(deps, joint, spouse, status, agi, app)

        # ---- standard deduction or itemized deductions
        in_special = 2018 <= Y <= 2025
        if itemize:
            reduced = item
            if in_special:
                self.T("68(f)", "section 68 does not apply to taxable years 2018 through 2025")
            elif agi > app:
                red = min(F(3, 100) * (agi - app), F(80, 100) * item)
                reduced = item - red
                self.T("68(a)", "AGI %s exceeds applicable amount %s: itemized deductions %s reduced by lesser of 3%% of excess (%s) or 80%% of deductions (%s) = %s -> %s" % (
                    fmt(agi), fmt(app), fmt(item), fmt(F(3, 100) * (agi - app)), fmt(F(80, 100) * item), fmt(red), fmt(reduced)))
            else:
                self.T("68(a)", "AGI does not exceed applicable amount: itemized deductions %s not reduced" % fmt(item))
            ti = agi - reduced - exemptions
            self.T("63(a)", "taxpayer itemizes: taxable income = AGI %s - itemized deductions %s - personal exemptions %s = %s" % (
                fmt(agi), fmt(reduced), fmt(exemptions), fmt(ti)))
        else:
            std = self.standard_deduction(status, joint, spouse, spouse_itemizes, deps)
            ti = agi - std - exemptions
            self.T("63(b)", "taxpayer does not itemize: taxable income = AGI %s - standard deduction %s - personal exemptions %s = %s" % (
                fmt(agi), fmt(std), fmt(exemptions), fmt(ti)))
        if ti < 0:
            self.T("63(a)", "taxable income is negative: treated as zero")
            ti = F(0)

        # ---- tax from table
        for hi, base, rate, lo, lab in rows:
            if hi is None or ti <= hi:
                tax = base + rate * (ti - lo)
                if lo == 0:
                    self.T(sec + lab, "%s%% of taxable income %s = %s" % (pg(rate * 100), fmt(ti), fmt(tax)))
                else:
                    self.T(sec + lab, "%s plus %s%% of the excess over %s (%s) = %s" % (fmt(base), pg(rate * 100), fmt(lo), fmt(ti - lo), fmt(tax)))
                return tax
        raise AssertionError

    # ------------------------------------------------------------ exemptions
    def exemptions(self, deps, joint, spouse, status, agi, app):
        tp, Y = self.tp, self.Y
        amt = F(2000)
        if 2018 <= Y <= 2025:
            amt = F(0)
            self.T("151(d)(5)", "taxable year %d is within 2018-2025: exemption amount is zero" % Y)
        else:
            self.T("151(d)(1)", "exemption amount is $2,000")
        if tobool(tp.get("dependent_of_another")):
            amt = F(0)
            self.T("151(d)(2)", "taxpayer is a dependent of another taxpayer: exemption amount is zero")
        if amt > 0 and agi > app:
            unit = F(1250) if status == "d" else F(2500)
            n = ceil_div(agi - app, unit)
            pct = min(F(100), 2 * n)
            amt = amt * (1 - pct / 100)
            self.T("151(d)(3)", "AGI %s exceeds applicable amount %s by %s: %d increments of %s -> applicable percentage %s%%; exemption amount reduced to %s" % (
                fmt(agi), fmt(app), fmt(agi - app), n, fmt(unit), pg(pct), fmt(amt)))
        count = 1
        self.T("151(b)", "exemption for the taxpayer")
        self.spouse_exempt = False
        if spouse is not None:
            if joint:
                count += 1
                self.spouse_exempt = True
                self.T("151(b)", "joint return: exemption for the spouse %s as a joint taxpayer" % spouse["name"])
            elif spouse["income"] == 0 and not tobool(spouse.get("dependent_of_another")):
                count += 1
                self.spouse_exempt = True
                self.T("151(b)", "separate return: additional exemption for spouse %s (no gross income, not a dependent of another)" % spouse["name"])
            else:
                self.T("151(b)", "no exemption for spouse %s on a separate return (has gross income or is a dependent of another)" % spouse["name"])
        for r in deps:
            count += 1
            self.T("151(c)", "exemption for dependent %s" % r["p"]["name"])
        total = amt * count
        self.T("151(a)", "%d exemption(s) x %s = %s" % (count, fmt(amt), fmt(total)))
        return total, amt, count

    # ------------------------------------------------------ standard deduction
    def standard_deduction(self, status, joint, spouse, spouse_itemizes, deps):
        tp, Y = self.tp, self.Y
        ttype = str(tp.get("type", "individual")).lower()
        if ttype != "individual":
            self.T("63(c)(6)(D)", "estate, trust or partnership: standard deduction is zero")
            return F(0)
        if self.nra(tp, Y):
            self.T("63(c)(6)(B)", "nonresident alien: standard deduction is zero")
            return F(0)
        if status == "d" and (tobool(tp.get("itemizes")) or spouse_itemizes):
            self.T("63(c)(6)(A)", "married filing separately and a spouse itemizes: standard deduction is zero")
            return F(0)
        special = 2018 <= Y <= 2025
        hoh_amt = F(18000) if special else F(4400)
        other = F(12000) if special else F(3000)
        if special:
            self.T("63(c)(7)", "taxable year %d (2018-2025): $18,000 substituted for $4,400 and $12,000 for $3,000" % Y)
        if status == "a":
            basic = 2 * other
            self.T("63(c)(2)(A)", "joint return or surviving spouse: basic standard deduction 200%% of %s = %s" % (fmt(other), fmt(basic)))
        elif status == "b":
            basic = hoh_amt
            self.T("63(c)(2)(B)", "head of household: basic standard deduction %s" % fmt(basic))
        else:
            basic = other
            self.T("63(c)(2)(C)", "other case: basic standard deduction %s" % fmt(basic))
        if tobool(tp.get("dependent_of_another")):
            earned = money(tp.get("earned_income"), tp["income"]) if tp.get("earned_income") is not None else tp["income"]
            cap = max(F(500), F(250) + earned)
            if basic > cap:
                self.T("63(c)(5)", "taxpayer is a dependent of another: basic standard deduction limited to greater of $500 or $250 + earned income %s = %s" % (fmt(earned), fmt(cap)))
                basic = cap
            else:
                self.T("63(c)(5)", "taxpayer is a dependent of another: limit %s does not reduce the basic standard deduction" % fmt(cap))
        # additional amounts, 63(f)
        unit = F(600)
        if not self.married and not self.ss:
            unit = F(750)
        add = F(0)
        parts = []
        if self.attained_65(tp):
            add += unit
            parts.append("taxpayer aged")
        if tobool(tp.get("blind")):
            add += unit
            parts.append("taxpayer blind")
        if spouse is not None and (joint or self.spouse_exempt):
            if self.attained_65(spouse):
                add += unit
                parts.append("spouse aged")
            if tobool(spouse.get("blind")):
                add += unit
                parts.append("spouse blind")
        if parts and unit == 750:
            self.T("63(f)(3)", "taxpayer is not married and not a surviving spouse: each additional amount is $750")
        if parts:
            self.T("63(f)", "additional amounts: %s -> %s" % (", ".join(parts), fmt(add)))
        else:
            self.T("63(f)", "no additional amounts for the aged or blind")
        total = basic + add
        self.T("63(c)(1)", "standard deduction = basic %s + additional %s = %s" % (fmt(basic), fmt(add), fmt(total)))
        return total

    # ===================================================================
    # Sections 3301 / 3306: employer excise tax
    # ===================================================================
    def excise(self):
        emp = self.case.get("employer")
        Y = self.Y
        if not emp:
            self.T("3301", "no employer data: no employment tax")
            return F(0)
        self.etype = str(emp.get("type", "private")).lower()
        self.american = tobool(emp.get("american"), False)
        groups = []
        for g in emp.get("employees") or []:
            groups.append(self.norm_group(g))
        self.groups = groups
        self.eday_entries = []
        for e in emp.get("employment_days") or []:
            self.eday_entries.append({
                "date": pdate(e.get("date")),
                "year": e.get("year"),
                "count": int(e.get("count", 1)),
                "individuals": int(e.get("individuals", 1)),
                "stype": str(e.get("service_type", "general")).lower(),
                "in_employment": tobool(e.get("in_employment"), True),
                "h2a": tobool(e.get("h2a_alien")),
            })
        self.T("3306(a)", "employer type %s; %d employee group(s)" % (self.etype, len(groups)))
        w = {}
        for y in (Y, Y - 1):
            w[y] = self.wages(y, quiet=(y != Y))
        e1, e2, e3 = self.employer_tests(w)
        gen, agr, dom = w[Y]["general"], w[Y]["agricultural"], w[Y]["domestic"]
        taxed = F(0)
        if e1:
            taxed += gen
            self.T("3301", "wages for non-domestic, non-agricultural employment %s taxed (employer under 3306(a)(1))" % fmt(gen))
        elif gen:
            self.T("3306(a)(4)", "not an employer under 3306(a)(1): wages %s for other service not taxed" % fmt(gen))
        if e1 or e2:
            taxed += agr
            if agr:
                self.T("3301", "wages for agricultural labor %s taxed" % fmt(agr))
        elif agr:
            self.T("3306(a)(4)", "not an employer under 3306(a)(1) or (2): agricultural wages %s not taxed" % fmt(agr))
        if e3:
            taxed += dom
            if dom:
                self.T("3301", "wages for domestic service %s taxed (employer under 3306(a)(3))" % fmt(dom))
        elif dom:
            self.T("3306(a)(3)", "not an employer under 3306(a)(3): domestic wages %s not taxed" % fmt(dom))
        tax = F(6, 100) * taxed
        self.T("3301", "6%% of total wages %s paid in %d = %s" % (fmt(taxed), Y, fmt(tax)))
        return tax

    def norm_group(self, g):
        g = dict(g)
        g["count"] = int(g.get("count", 1))
        g["name"] = g.get("name", "employees")
        g["stype"] = str(g.get("service_type", "general")).lower()
        if g["stype"] not in ("general", "agricultural", "domestic"):
            raise CaseError("service_type must be general, agricultural or domestic")
        g["loc"] = str(g.get("location", "us")).lower()
        pays = []
        raw = list(g.get("payments") or [])
        if g.get("amount") is not None and g.get("payments") is None:
            raw.append({"year": g.get("year"), "amount": g["amount"], "date": g.get("date")})
        for p in raw:
            d = pdate(p.get("date"))
            sd = pdate(p.get("service_date")) or d
            yr = p.get("year")
            yr = int(yr) if yr is not None else (d.year if d else None)
            if yr is None:
                raise CaseError("payment needs 'year' or 'date'")
            pays.append({
                "year": yr, "date": d, "sdate": sd, "amount": money(p.get("amount")),
                "medium": str(p.get("medium", "cash")).lower(),
                "kind": str(p.get("kind", "remuneration")).lower(),
                "course": tobool(p.get("in_course_of_trade_or_business"), True),
                "term_reason": str(p.get("termination_reason", "")).lower(),
                "plan": tobool(p.get("under_employer_plan"), True),
                "anyway": tobool(p.get("would_have_been_paid_anyway"), False),
            })
        pays.sort(key=lambda p: (p["date"] or date(p["year"], 12, 31)))
        g["pays"] = pays
        g["death"] = pdate(g.get("death_date"))
        return g

    # ---- employment, 3306(c)
    def not_employment(self, g, pay, ignore_agri=False, ignore_dom=False, year=None):
        """Reason the service is not 'employment', or None if it is."""
        year = year or pay["year"]
        sd = pay["sdate"]
        et = self.etype
        if not tobool(g.get("is_employee"), True):
            return "3306(c): not performed by an employee"
        loc = g["loc"]
        if loc in ("us", "united_states", "within_us"):
            pass
        elif loc in ("outside_us", "abroad", "outside"):
            if not (tobool(g.get("us_citizen")) and self.american):
                return "3306(c)(B): performed outside the United States, not by a U.S. citizen as employee of an American employer"
        elif loc in ("contiguous_country_with_agreement", "contiguous"):
            return "3306(c)(B): performed in a contiguous country with an unemployment-compensation agreement"
        else:
            raise CaseError("location must be us, outside_us or contiguous_country_with_agreement")
        if g["stype"] == "agricultural":
            if tobool(g.get("h2a_alien")):
                return "3306(c)(1)(B): agricultural labor by an H-2A alien"
            if not ignore_agri and not self.agri_test(year):
                return "3306(c)(1)(A): agricultural labor not performed for a person meeting the $20,000 / 5-individual test"
        if g["stype"] == "domestic" and not ignore_dom and not self.dom_test(year):
            return "3306(c)(2): domestic service for a person who paid less than $1,000 cash remuneration"
        rel = str(g.get("relationship_to_employer", "other")).lower()
        if rel == "spouse":
            return "3306(c)(5)(A): service by an individual in the employ of their spouse"
        if rel in ("parent", "father", "mother"):
            return "3306(c)(5)(A): service by an individual in the employ of their son or daughter"
        if rel in ("child", "son", "daughter"):
            u21 = g.get("under_21")
            if u21 is None and g.get("birth_date") and sd:
                b = pdate(g["birth_date"])
                age = sd.year - b.year - ((sd.month, sd.day) < (b.month, b.day))
                u21 = age < 21
            elif u21 is not None:
                u21 = flag_on(u21, sd, year)
            if u21:
                return "3306(c)(5)(B): service by a child under 21 in the employ of their parent"
        if et in ("us_government", "united_states", "federal"):
            return "3306(c)(6): service in the employ of the United States Government"
        if et in ("state", "political_subdivision"):
            return "3306(c)(7): service in the employ of a State or political subdivision"
        if et == "foreign_government":
            return "3306(c)(11): service in the employ of a foreign government"
        if et == "international_organization":
            return "3306(c)(16): service in the employ of an international organization"
        if et == "school":
            if flag_on(g.get("student_of_employer"), sd, year):
                return "3306(c)(10)(A)(i): service by a student enrolled and regularly attending classes at the employing school"
            if flag_on(g.get("spouse_of_student_of_employer"), sd, year):
                return "3306(c)(10)(A)(ii): service by the spouse of such a student"
        if et == "hospital" and flag_on(g.get("patient_of_employer"), sd, year):
            return "3306(c)(10)(B): service by a patient of the employing hospital"
        if et in ("hospital", "nurses_training_school") and flag_on(g.get("student_nurse"), sd, year):
            return "3306(c)(13): service as a student nurse"
        if flag_on(g.get("committed_to_penal_institution"), sd, year):
            return "3306(c)(21): service performed by a person committed to a penal institution"
        return None

    def agri_test(self, y):
        """3306(c)(1)(A): employer test for agricultural labor with respect to year y."""
        for yy in (y, y - 1):
            cash = sum(p["amount"] * g["count"] for g in self.groups if g["stype"] == "agricultural"
                       for p in g["pays"] if p["year"] == yy and p["medium"] == "cash")
            if cash >= 20000:
                return True
            if self.ten_days(yy, "agricultural", 5, include_h2a=True):
                return True
        return False

    def dom_test(self, y):
        for yy in (y, y - 1):
            cash = sum(p["amount"] * g["count"] for g in self.groups if g["stype"] == "domestic"
                       for p in g["pays"] if p["year"] == yy and p["medium"] == "cash")
            if cash >= 1000:
                return True
        return False

    def ten_days(self, yy, stype, threshold, include_h2a=False, need_emp=False):
        """True if on each of some 10 days in year yy, each in a different calendar
        week, at least `threshold` individuals were employed (service type stype)."""
        weeks = set()
        extra = 0
        for e in self.eday_entries:
            if e["stype"] != stype:
                continue
            if e["h2a"] and not include_h2a:
                continue
            if need_emp and not e["in_employment"]:
                continue
            if e["individuals"] < threshold:
                continue
            if e["date"] is not None:
                if e["date"].year != yy:
                    continue
                iso = e["date"].isocalendar()
                weeks.add((iso[0], iso[1]))
            elif e["year"] is not None and int(e["year"]) == yy:
                extra += e["count"]
        return len(weeks) + extra >= 10

    # ---- wages, 3306(b)
    def wage_exclusion(self, g, pay):
        k = pay["kind"]
        if k in ("sickness_or_accident_plan", "sickness", "accident", "disability_plan") and pay["plan"]:
            return "3306(b)(2)(A): payment under a plan on account of sickness or accident disability"
        if k in ("death_plan", "death_benefit") and pay["plan"]:
            return "3306(b)(2)(C): payment under a plan on account of death"
        if pay["medium"] != "cash" and not pay["course"]:
            return "3306(b)(7): non-cash remuneration for service not in the course of the employer's trade or business"
        if k in ("termination_plan", "termination", "severance"):
            if pay["term_reason"] in ("death", "disability_retirement", "retirement_for_disability", "disability") and pay["plan"] and not pay["anyway"]:
                return "3306(b)(10): payment upon/after termination because of death or retirement for disability under an employer plan"
        if g["stype"] == "agricultural" and pay["medium"] != "cash":
            return "3306(b)(11): agricultural labor remuneration paid in a medium other than cash"
        if k in ("survivor_payment", "survivor", "estate_payment"):
            if g["death"] is not None and pay["year"] > g["death"].year:
                return "3306(b)(15): payment to a survivor or the estate of a former employee after the calendar year of death"
        return None

    def wages(self, y, quiet=False, ignore_agri=False, ignore_dom=False):
        """Total 3306(b) wages paid in calendar year y, by category."""
        tot = {"general": F(0), "agricultural": F(0), "domestic": F(0),
               "domestic_cash": F(0)}
        for g in self.groups:
            used = F(0)
            for pay in g["pays"]:
                if pay["year"] != y:
                    continue
                why = self.not_employment(g, pay, ignore_agri=ignore_agri, ignore_dom=ignore_dom)
                if why:
                    if not quiet:
                        self.T("3306(c)", "%s: payment %s not for employment (%s)" % (g["name"], fmt(pay["amount"]), why))
                    continue
                ex = self.wage_exclusion(g, pay)
                if ex:
                    if not quiet:
                        self.T("3306(b)", "%s: payment %s excluded from wages (%s)" % (g["name"], fmt(pay["amount"]), ex))
                    continue
                room = max(F(0), F(7000) - used)
                inc = min(pay["amount"], room)
                used += inc
                if not quiet:
                    if inc < pay["amount"]:
                        self.T("3306(b)(1)", "%s: payment %s per employee; only %s counts, since remuneration over $7,000 in the year is not wages (%d employee(s))" % (g["name"], fmt(pay["amount"]), fmt(inc), g["count"]))
                    else:
                        self.T("3306(b)", "%s: payment %s per employee for employment is wages (%d employee(s))" % (g["name"], fmt(pay["amount"]), g["count"]))
                tot[g["stype"]] += inc * g["count"]
                if g["stype"] == "domestic" and pay["medium"] == "cash":
                    tot["domestic_cash"] += inc * g["count"]
        if not quiet:
            self.T("3306(b)", "wages paid in %d: general %s, agricultural %s, domestic %s" % (
                y, fmt(tot["general"]), fmt(tot["agricultural"]), fmt(tot["domestic"])))
        return tot

    def employer_tests(self, w):
        Y = self.Y
        # (a)(1)
        e1 = False
        for y in (Y, Y - 1):
            wy = w[y]["general"] + w[y]["agricultural"]
            if wy >= 1500:
                self.T("3306(a)(1)(A)", "wages of %s paid in %d (not counting domestic service) are $1,500 or more: employer" % (fmt(wy), y))
                e1 = True
                break
            if self.ten_days(y, "general", 1, need_emp=True):
                self.T("3306(a)(1)(B)", "on each of 10 days in %d, each in a different week, at least one individual was employed: employer" % y)
                e1 = True
                break
        if not e1:
            self.T("3306(a)(1)", "not an employer under paragraph (1)")
        # (a)(2)
        e2 = False
        for y in (Y, Y - 1):
            wa = self.wages(y, quiet=True, ignore_agri=True)["agricultural"]
            if wa >= 20000:
                self.T("3306(a)(2)(A)", "wages for agricultural labor of %s paid in %d are $20,000 or more: employer" % (fmt(wa), y))
                e2 = True
                break
            if self.ten_days(y, "agricultural", 5, need_emp=True):
                self.T("3306(a)(2)(B)", "on each of 10 days in %d, each in a different week, at least 5 individuals were employed in agricultural labor: employer" % y)
                e2 = True
                break
        if not e2:
            self.T("3306(a)(2)", "not an employer under paragraph (2) (agricultural labor)")
        # (a)(3)
        e3 = False
        for y in (Y, Y - 1):
            wd = self.wages(y, quiet=True, ignore_dom=True)["domestic_cash"]
            if wd >= 1000:
                self.T("3306(a)(3)", "cash wages for domestic service of %s paid in %d are $1,000 or more: employer" % (fmt(wd), y))
                e3 = True
                break
        if not e3:
            self.T("3306(a)(3)", "not an employer under paragraph (3) (domestic service)")
        return e1, e2, e3

    # ===================================================================
    def run(self):
        self.setup()
        self.T("input", "taxable (calendar) year %d, taxpayer %s" % (self.Y, self.tp["name"]))
        excise = self.excise()
        income = self.income_tax()
        total = excise + income
        self.T("total", "income tax %s + employer tax %s = %s" % (fmt(income), fmt(excise), fmt(total)))
        print("= %d" % rnd(total))
        return rnd(total)


def main(argv):
    if len(argv) != 2:
        print("usage: tax.py case.json", file=sys.stderr)
        return 2
    with open(argv[1]) as f:
        case = json.load(f)
    if isinstance(case, list):
        if len(case) != 1:
            print("file holds a list of cases; give one case object", file=sys.stderr)
            return 2
        case = case[0]
    try:
        Model(case).run()
    except CaseError as e:
        print("INPUT ERROR: %s" % e, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
