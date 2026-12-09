"""Validate format goldens: everything in tests/<kind>/valid must pass and
everything in tests/<kind>/invalid must fail, for captures, feedback reports,
triage results, manifests, vectors, exchanges, version cases,
evidence reports, owners files, store plans, store runs, fill cases, readiness specs and
readiness assessments and kernels. Evidence reports, diffs and readiness assessments named on
the command line are checked too
(python tools/check_captures.py REPORT.json). Also checks the committed outputs of
the feedback-sources and export-formats examples against their schemas."""

import json
import pathlib
import sys

import jsonschema

from referencing import Registry, Resource

ROOT = pathlib.Path(__file__).resolve().parent.parent


def load_schema(name):
    return json.loads((ROOT / "schema" / name).read_text())


SCHEMAS = {
    name: load_schema(name)
    for name in (
        "capture.schema.json",
        "report.schema.json",
        "triage.schema.json",
        "manifest.schema.json",
        "vectors.schema.json",
        "graph.schema.json",
        "refresh.schema.json",
        "exchanges.schema.json",
        "versions.schema.json",
        "evidence.schema.json",
        "evidence-diff.schema.json",
        "owners.schema.json",
        "store-facets.schema.json",
        "store-plan.schema.json",
        "store-run.schema.json",
        "store-dialect.schema.json",
        "fill-cases.schema.json",
        "findings.schema.json",
        "finding-counts.schema.json",
        "readiness-spec.schema.json",
        "readiness.schema.json",
        "rule-reviews.schema.json",
        "spec-check.schema.json",
        "kernel.schema.json",
        "pr-comment.schema.json",
        "calls.schema.json",
        "conflicts.schema.json",
        "decisions.schema.json",
        "choice.schema.json",
        "tickets.schema.json",
    )
}
REGISTRY = Registry().with_resources(
    (s["$id"], Resource.from_contents(s)) for s in SCHEMAS.values()
)


def validator(name):
    return jsonschema.Draft202012Validator(
        SCHEMAS[name], registry=REGISTRY, format_checker=jsonschema.FormatChecker()
    )


VALIDATOR = validator("capture.schema.json")
REPORT = validator("report.schema.json")
TRIAGE = validator("triage.schema.json")
MANIFEST = validator("manifest.schema.json")
VECTORS = validator("vectors.schema.json")
GRAPH = validator("graph.schema.json")
REFRESH = validator("refresh.schema.json")
EXCHANGES = validator("exchanges.schema.json")
VERSIONS = validator("versions.schema.json")
EVIDENCE = validator("evidence.schema.json")
EVIDENCE_DIFF = validator("evidence-diff.schema.json")
OWNERS = validator("owners.schema.json")
PR_COMMENT = validator("pr-comment.schema.json")
RULE_REVIEWS = validator("rule-reviews.schema.json")
SPEC_CHECK = validator("spec-check.schema.json")
STORE_FACETS = validator("store-facets.schema.json")
STORE_PLAN = validator("store-plan.schema.json")
STORE_RUN = validator("store-run.schema.json")
STORE_DIALECT = validator("store-dialect.schema.json")
FILL_CASES = validator("fill-cases.schema.json")
FINDINGS = validator("findings.schema.json")
FINDING_COUNTS = validator("finding-counts.schema.json")
READINESS_SPEC = validator("readiness-spec.schema.json")
READINESS = validator("readiness.schema.json")
KERNEL = validator("kernel.schema.json")
CONFLICTS = validator("conflicts.schema.json")
DECISIONS = validator("decisions.schema.json")
CHOICE = validator("choice.schema.json")
TICKETS = validator("tickets.schema.json")


def problems(capture):
    """Schema errors plus the rules JSON Schema can't express."""
    errs = [e.message for e in VALIDATOR.iter_errors(capture)]
    if errs:
        return errs
    prev_end = 0
    for r in capture["ranges"]:
        if r["end"] < r["start"]:
            errs.append(f"range {r} ends before it starts")
        if r["start"] <= prev_end:
            errs.append(f"range {r} overlaps or is out of order")
        prev_end = r["end"]
    return errs


def manifest_problems(doc):
    errs = [e.message for e in MANIFEST.iter_errors(doc)]
    if errs:
        return errs
    seen = set()
    for l in doc["links"]:
        key = (l["lean"], l["owner"], l["symbol"])
        if key in seen:
            errs.append(f"link {key} appears twice")
        seen.add(key)
    return errs


def vectors_problems(doc):
    errs = [e.message for e in VECTORS.iter_errors(doc)]
    if errs:
        return errs
    ids = set()
    for c in doc["cases"]:
        if c["id"] in ids:
            errs.append(f"case id {c['id']} appears twice")
        ids.add(c["id"])
        if len(c["states"]) != len(c["ops"]):
            errs.append(f"case {c['id']} has {len(c['ops'])} operations but {len(c['states'])} states")
    return errs


def graph_problems(doc):
    errs = [e.message for e in GRAPH.iter_errors(doc)]
    if errs:
        return errs
    names = [n["name"] for n in doc["nodes"]]
    if len(set(names)) != len(names):
        errs.append("a node appears twice")
    for n in doc["nodes"]:
        for u in n["uses"]:
            if u not in names:
                errs.append(f"{n['name']} uses {u}, which isn't a node")
    return errs


def exchanges_problems(doc):
    errs = [e.message for e in EXCHANGES.iter_errors(doc)]
    if errs:
        return errs
    ids = [c["id"] for c in doc["cases"]]
    if len(set(ids)) != len(ids):
        errs.append("a case id appears twice")
    return errs


def versions_problems(doc):
    errs = [e.message for e in VERSIONS.iter_errors(doc)]
    if errs:
        return errs
    if doc["to"] <= doc["from"]:
        errs.append("to must be a later revision than from")
    news = [json.dumps(c["new"], sort_keys=True) for c in doc["cases"]]
    if len(set(news)) != len(news):
        errs.append("a new message appears twice")
    return errs


def evidence_problems(doc):
    """tribrach.evidence.v1: the schema, the overall level is the weakest
    claim's (Level.all; proved with no claims), and claim keys are unique
    (Claim.key)."""
    errs = [e.message for e in EVIDENCE.iter_errors(doc)]
    if errs:
        return errs
    order = EVIDENCE.schema["$defs"]["level"]["enum"]
    claims = [(s["name"], c) for s in doc["sections"] for c in s["claims"]]
    weakest = min((c["level"] for _, c in claims), key=order.index, default="proved")
    if doc["level"] != weakest:
        errs.append(f"overall level {doc['level']} but the weakest claim is {weakest}")
    keys = [f"contract:{c['contract']}" if "contract" in c else f"{n}/{c['subject']}" for n, c in claims]
    for k in sorted({k for k in keys if keys.count(k) > 1}):
        errs.append(f"TR0601 two claims share the key {k}")
    return errs


def store_facets_problems(doc):
    errs = [e.message for e in STORE_FACETS.iter_errors(doc)]
    if errs:
        return errs
    from conformance import facet_issues
    return facet_issues(doc)


def store_plan_problems(doc):
    errs = [e.message for e in STORE_PLAN.iter_errors(doc)]
    if errs:
        return errs
    ids = [c["id"] for c in doc["cases"]]
    errs += [f"case {i} appears twice" for i in sorted({i for i in ids if ids.count(i) > 1})]
    for c in doc["cases"]:
        for n, step in enumerate(c["steps"], 1):
            if step["session"] not in c["sessions"]:
                errs.append(f"case {c['id']} step {n} runs on unknown session {step['session']}")
    return errs


def expr_cols(e):
    if "col" in e:
        return [e["col"]]
    return [c for a in e.get("args", []) for c in expr_cols(a)]


def expect_disagrees(expect, verdict):
    if "accepts" in expect:
        return not verdict["accepts"]
    return verdict["accepts"] or verdict["fails"] != expect["refuses"]


def fill_cases_problems(doc):
    errs = [e.message for e in FILL_CASES.iter_errors(doc)]
    if errs:
        return errs
    ids = [f["id"] for f in doc["fills"]]
    errs += [f"fill {i} appears twice" for i in sorted({i for i in ids if ids.count(i) > 1})]
    for f in doc["fills"]:
        cids = [c["id"] for c in f["cases"]]
        errs += [f"fill {f['id']}: case {i} appears twice" for i in sorted({i for i in cids if cids.count(i) > 1})]
        if f["fill"]["col"] not in [c["name"] for c in f["new"]["columns"]]:
            errs.append(f"fill {f['id']}: the new table has no column {f['fill']['col']}")
        old_cols = [c["name"] for c in f["old"]["columns"]]
        errs += [f"fill {f['id']}: the old table has no column {c}" for c in expr_cols(f["fill"]["expr"]) if c not in old_cols]
        for c in f["cases"]:
            if expect_disagrees(c["expect"], c["outcome"]["new"]):
                errs.append(f"fill {f['id']}: case {c['id']} expects {c['expect']} but the new table {'accepts' if c['outcome']['new']['accepts'] else 'fails ' + str(c['outcome']['new']['fails'])}")
    return errs


def findings_problems(doc):
    errs = [e.message for e in FINDINGS.iter_errors(doc)]
    if errs:
        return errs
    from conformance import finding_verdict
    ids = [f["id"] for f in doc["findings"]]
    errs += [f"finding {i} appears twice" for i in sorted({i for i in ids if ids.count(i) > 1})]
    for f in doc["findings"]:
        for what in ("assumptions", "remedies"):
            xs = [x["id"] for x in f[what]]
            errs += [f"finding {f['id']}: {what[:-1]} {i} appears twice" for i in sorted({i for i in xs if xs.count(i) > 1})]
        want = finding_verdict(f, None)
        if f["verdict"] != want:
            errs.append(f"finding {f['id']}: verdict {f['verdict']}, but the rule gives {want} with no count")
    return errs


def store_dialect_problems(doc):
    errs = [e.message for e in STORE_DIALECT.iter_errors(doc)]
    if errs:
        return errs
    from conformance import dialect_issues
    return dialect_issues(doc)


def readiness_spec_problems(doc):
    errs = [e.message for e in READINESS_SPEC.iter_errors(doc)]
    if errs:
        return errs
    ids = [o["id"] for o in doc["obligations"]]
    return [f"obligation {i} appears twice" for i in sorted({i for i in ids if ids.count(i) > 1})]


def readiness_problems(doc):
    """tribrach.readiness.v1: the schema, and each obligation's level and
    status, the verdict and the reasons follow from the claims listed
    (Tribrach.Readiness.statusOf, verdictOf)."""
    errs = [e.message for e in READINESS.iter_errors(doc)]
    if errs:
        return errs
    order = EVIDENCE.schema["$defs"]["level"]["enum"]
    open_ = []
    for o in doc["obligations"]:
        levels = [c["level"] for c in o["claims"]]
        if o["missing"] or not levels:
            level = "refuted" if "refuted" in levels else "unknown"
        else:
            level = min(levels, key=order.index)
        if "refuted" in levels:
            status = "blocked"
        elif o["missing"] or not levels or order.index(level) < order.index(o["needs"]):
            status = "unresolved"
        elif "assumed" in levels:
            status = "met-assuming"
        else:
            status = "met"
        if o["level"] != level:
            errs.append(f"obligation {o['id']} is at {o['level']} but its weakest claim is {level}")
        if o["status"] != status:
            errs.append(f"obligation {o['id']} is {o['status']} but its claims make it {status}")
        if o["mandatory"] and status in ("blocked", "unresolved"):
            open_.append(o["id"])
    if open_:
        verdict = "not-ready"
    elif any(o["mandatory"] and o["status"] == "met-assuming" for o in doc["obligations"]):
        verdict = "ready-assuming"
    else:
        verdict = "ready"
    if doc["verdict"] != verdict:
        errs.append(f"verdict {doc['verdict']} but the obligations make it {verdict}")
    if [r.split(":")[0] for r in doc["reasons"]] != open_:
        errs.append(f"reasons must name each open mandatory obligation, in order: {', '.join(open_) or 'none'}")
    return errs


def kernel_problems(doc):
    """The schema, then what Tribrach.Kernel checks: well formed (typeErrors),
    and each case's output is what the body gives (disagreements)."""
    errs = [e.message for e in KERNEL.iter_errors(doc)]
    if errs:
        return errs
    from conformance import k_disagreements, k_type_errors
    errs = k_type_errors(doc)
    if errs:
        return errs
    return [f"case {i} disagrees with the body" for i in k_disagreements(doc)]


def schema_only(v):
    return lambda doc: [e.message for e in v.iter_errors(doc)]


def check_goldens(folder, check):
    failed = False
    for kind, should_pass in (("valid", True), ("invalid", False)):
        for path in sorted((ROOT / "tests" / folder / kind).glob("*.json")):
            errs = check(json.loads(path.read_text()))
            ok = (not errs) == should_pass
            label = "ok  " if ok else "FAIL"
            detail = "" if should_pass else f" ({errs[0] if errs else 'accepted'})"
            print(f"{label} {folder}/{kind}/{path.name}{detail}")
            failed |= not ok
    return failed


def check_outputs():
    """The feedback-sources example's committed outputs follow the schemas."""
    failed = False
    expected = ROOT / "examples" / "feedback-sources" / "expected"
    docs = [("reports.json", REPORT, d) for d in json.loads((expected / "reports.json").read_text())]
    for line in (expected / "triage.jsonl").read_text().splitlines():
        docs.append(("triage.jsonl", TRIAGE, json.loads(line)))
    for name, v, doc in docs:
        errs = [e.message for e in v.iter_errors(doc)]
        label = "ok  " if not errs else "FAIL"
        ident = doc.get("id") or doc.get("report")
        print(f"{label} feedback-sources/expected/{name} {ident}{' (' + errs[0] + ')' if errs else ''}")
        failed |= bool(errs)
    return failed


def check_exports():
    """The export example's committed outputs and the replay conformance
    vectors follow the manifest and vectors formats."""
    failed = False
    out = ROOT / "examples" / "export-formats" / "exported"
    docs = [
        ("export-formats/exported/counter.manifest.json", manifest_problems, json.loads((out / "counter.manifest.json").read_text())),
        ("export-formats/exported/counter.vectors.json", vectors_problems, json.loads((out / "counter.vectors.json").read_text())),
        ("export-formats/exported/counter.all.vectors.json", vectors_problems, json.loads((out / "counter.all.vectors.json").read_text())),
        ("export-formats/exported/tribrach.graph.json", graph_problems, json.loads((out / "tribrach.graph.json").read_text())),
        *[(f"parking-postgres/exported/{n}", check, json.loads((ROOT / "examples" / "parking-postgres" / "exported" / n).read_text()))
          for n, check in (("parking.manifest.json", manifest_problems), ("parking.vectors.json", vectors_problems),
                           ("tribrach.graph.json", graph_problems))],
        *[(f"dto-parking/exported/exchanges/{p.name}", exchanges_problems, json.loads(p.read_text()))
          for p in sorted((ROOT / "examples" / "dto-parking" / "exported" / "exchanges").glob("*.json"))],
        *[(f"dto-parking/exported/versions/{p.name}", versions_problems, json.loads(p.read_text()))
          for p in sorted((ROOT / "examples" / "dto-parking" / "exported" / "versions").glob("*.json"))],
        *[(f"conformance/evidence.json report {c['id']}", lambda d: [e for e in evidence_problems(d) if not e.startswith("TR0601")], c["report"])
          for c in json.loads((ROOT / "tests" / "conformance" / "evidence.json").read_text())["reports"]],
        *[(f"conformance/evidence.json diff {c['id']}", schema_only(EVIDENCE_DIFF), c["expect"])
          for c in json.loads((ROOT / "tests" / "conformance" / "evidence.json").read_text())["diffs"]],
        ("conformance/evidence.json owners file", schema_only(OWNERS),
         json.loads((ROOT / "tests" / "conformance" / "evidence.json").read_text())["owners"]["file"]),
        ("conformance/evidence.json diff with owners", schema_only(EVIDENCE_DIFF),
         json.loads((ROOT / "tests" / "conformance" / "evidence.json").read_text())["ownedDiff"]["expect"]),
        ("conformance/evidence.json re-keyed diff with owners", schema_only(EVIDENCE_DIFF),
         json.loads((ROOT / "tests" / "conformance" / "evidence.json").read_text())["ownedKeyed"]["expect"]),
        ("conformance/store-facets.json facets", store_facets_problems,
         json.loads((ROOT / "tests" / "conformance" / "store-facets.json").read_text())["facets"]),
        *[(f"conformance/store-facets.json import {c['id']} report", evidence_problems, c["expect"]["report"])
          for c in json.loads((ROOT / "tests" / "conformance" / "store-facets.json").read_text())["imports"]
          if "report" in c["expect"]],
        *[(f"conformance/store-facets.json import {c['id']} statement findings", findings_problems, c["expect"]["statementFindings"])
          for c in json.loads((ROOT / "tests" / "conformance" / "store-facets.json").read_text())["imports"]
          if "statementFindings" in c["expect"]],
        ("conformance/store-plan.json plan", store_plan_problems,
         json.loads((ROOT / "tests" / "conformance" / "store-plan.json").read_text())["plan"]),
        *[(f"conformance/store-plan.json run {c['id']}", schema_only(STORE_RUN), c["run"])
          for c in json.loads((ROOT / "tests" / "conformance" / "store-plan.json").read_text())["runs"]],
        *[(f"conformance/store-plan.json claim {c['id']}", lambda d: [e.message for e in EVIDENCE.iter_errors(d)],
           {"format": "tribrach.evidence.v1", "title": "t", "level": c["claim"]["level"], "sections": [{"name": "s", "claims": [c["claim"]]}]})
          for c in json.loads((ROOT / "tests" / "conformance" / "store-plan.json").read_text())["runs"]],
        *[(f"conformance/store-dialect.json dialect {d['id']}",
           (store_dialect_problems if d["id"] != "example.broken.v1" else schema_only(STORE_DIALECT)), d)
          for d in json.loads((ROOT / "tests" / "conformance" / "store-dialect.json").read_text())["dialects"]],
        ("conformance/store-dialect.json plan from the table suite", store_plan_problems,
         json.loads((ROOT / "tests" / "conformance" / "store-dialect.json").read_text())["plan"]["plan"]),
        ("conformance/store-dialect.json plan from the fill suite", store_plan_problems,
         json.loads((ROOT / "tests" / "conformance" / "store-dialect.json").read_text())["fillPlan"]["plan"]),
        *[(f"conformance/store-dialect.json render {c['id']} dialect", schema_only(STORE_DIALECT), c["dialect"])
          for c in json.loads((ROOT / "tests" / "conformance" / "store-dialect.json").read_text())["render"]],
        *[(f"conformance/readiness.json spec {c['id']}", readiness_spec_problems, c["spec"])
          for c in json.loads((ROOT / "tests" / "conformance" / "readiness.json").read_text())["cases"]],
        *[(f"conformance/readiness.json report {c['id']}/{r['title']}", evidence_problems, r)
          for c in json.loads((ROOT / "tests" / "conformance" / "readiness.json").read_text())["cases"] for r in c["reports"]],
        *[(f"conformance/readiness.json assessment {c['id']}", readiness_problems, c["expect"])
          for c in json.loads((ROOT / "tests" / "conformance" / "readiness.json").read_text())["cases"]],
        *[(f"conformance/calls.json {c['id']}", schema_only(validator("calls.schema.json")), c["calls"])
          for c in json.loads((ROOT / "tests" / "conformance" / "calls.json").read_text())["cases"]],
        ("conformance/findings.json findings", findings_problems,
         json.loads((ROOT / "tests" / "conformance" / "findings.json").read_text())["findings"]),
        ("conformance/findings.json counts", schema_only(FINDING_COUNTS),
         json.loads((ROOT / "tests" / "conformance" / "findings.json").read_text())["counts"]),
        ("parking-postgres/exported/parking.findings.json", findings_problems,
         json.loads((ROOT / "examples" / "parking-postgres" / "exported" / "parking.findings.json").read_text())),
        ("conformance/fill.json", fill_cases_problems, json.loads((ROOT / "tests" / "conformance" / "fill.json").read_text())),
        ("parking-postgres/exported/parking.fills.json", fill_cases_problems,
         json.loads((ROOT / "examples" / "parking-postgres" / "exported" / "parking.fills.json").read_text())),
        *[(f"conformance/kernels.json {k['id']}", kernel_problems, k)
          for k in json.loads((ROOT / "tests" / "conformance" / "kernels.json").read_text())["kernels"]],
        *[(f"conformance/kernels.json malformed {c['id']} (schema only)", schema_only(KERNEL), c["kernel"])
          for c in json.loads((ROOT / "tests" / "conformance" / "kernels.json").read_text())["malformed"]],
        *[(f"{p.parent.parent.parent.name}/exported/kernels/{p.name}", kernel_problems, json.loads(p.read_text()))
          for p in sorted((ROOT / "examples").glob("*/exported/kernels/*.json"))],
        ("conformance/replay.json vectors", vectors_problems, json.loads((ROOT / "tests" / "conformance" / "replay.json").read_text())["vectors"]),
    ]
    for name, check, doc in docs:
        errs = check(doc)
        print(f"{'ok  ' if not errs else 'FAIL'} {name}{' (' + errs[0] + ')' if errs else ''}")
        failed |= bool(errs)
    return failed


def main():
    failed = check_goldens("captures", problems)
    failed |= check_goldens("reports", schema_only(REPORT))
    failed |= check_goldens("triage", schema_only(TRIAGE))
    failed |= check_goldens("manifests", manifest_problems)
    failed |= check_goldens("vectors", vectors_problems)
    failed |= check_goldens("graphs", graph_problems)
    failed |= check_goldens("refresh", schema_only(REFRESH))
    failed |= check_goldens("exchanges", exchanges_problems)
    failed |= check_goldens("versions", versions_problems)
    failed |= check_goldens("evidence", evidence_problems)
    failed |= check_goldens("owners", schema_only(OWNERS))
    failed |= check_goldens("pr-comments", schema_only(PR_COMMENT))
    failed |= check_goldens("rule-reviews", schema_only(RULE_REVIEWS))
    failed |= check_goldens("spec-checks", schema_only(SPEC_CHECK))
    failed |= check_goldens("conflicts", schema_only(CONFLICTS))
    failed |= check_goldens("decisions", schema_only(DECISIONS))
    failed |= check_goldens("choices", schema_only(CHOICE))
    failed |= check_goldens("tickets", schema_only(TICKETS))
    failed |= check_goldens("store-facets", store_facets_problems)
    failed |= check_goldens("store-plans", store_plan_problems)
    failed |= check_goldens("store-runs", schema_only(STORE_RUN))
    failed |= check_goldens("store-dialects", store_dialect_problems)
    failed |= check_goldens("fill-cases", fill_cases_problems)
    failed |= check_goldens("findings", findings_problems)
    failed |= check_goldens("finding-counts", schema_only(FINDING_COUNTS))
    failed |= check_goldens("readiness-specs", readiness_spec_problems)
    failed |= check_goldens("readiness", readiness_problems)
    failed |= check_goldens("kernels", kernel_problems)
    for path in sys.argv[1:]:
        doc = json.loads(pathlib.Path(path).read_text())
        check = {"tribrach.evidence-diff.v1": schema_only(EVIDENCE_DIFF), "tribrach.conflicts.v1": schema_only(CONFLICTS),
                 "tribrach.decisions.v1": schema_only(DECISIONS), "tribrach.choice.v1": schema_only(CHOICE), "tribrach.readiness.v1": readiness_problems,
                 "tribrach.readiness-spec.v1": readiness_spec_problems,
                 "tribrach.vectors.v1": vectors_problems}.get(doc.get("format"), evidence_problems)
        errs = check(doc)
        print(f"{'ok  ' if not errs else 'FAIL'} {path}{' (' + errs[0] + ')' if errs else ''}")
        failed |= bool(errs)
    failed |= check_outputs()
    failed |= check_exports()
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
