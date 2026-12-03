"""State the statute once, then decide each case with it.

  python once.py translate --arm tribrach|python --data DIR --work WORK [--model M]
  python once.py cases     --arm tribrach|python --data DIR --work WORK [--model M] [--jobs 4] [--limit N]

`translate` runs one headless Claude Code session that turns the SARA statute
into a model: a Tribrach project (rules with why trees plus an amount with a
trace, see lawkit/README.md) or, as the control, a Python calculator. It sees
the statute and LegalBench's 4 training cases with their answers, never the
test cases.

`cases` then runs one fresh session per test case in a copy of that model,
made read-only. The session writes the case as input, runs the model, checks
the output against the case, and answers. A case the model cannot represent
is answered as well as the session can, and noted.
"""
import argparse, csv, json, os, shutil, stat, subprocess, sys, time, uuid
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

csv.field_size_limit(10**9)
HERE = Path(__file__).resolve().parent
TRIBRACH = Path(os.environ.get("LEGAL_TRIBRACH", "/opt/tribrach"))
TOOLS = "Bash,Read,Grep,Glob,Write,Edit"
ANSWER = {"type": "object", "properties": {
    "tax": {"type": "integer"},
    "model_gap": {"type": "string", "description": "Empty, or what the model could not represent for this case."}},
    "required": ["tax", "model_gap"]}

TRANSLATE = {
    "tribrach": """Turn the statutes in {d}/statute.md into a Tribrach model in {d}/model, so that any case
under these statutes can be decided by writing it as JSON and running `{d}/model/why <case.json>`.
Read {d}/model/README.md first. Write the status questions (marital status, surviving spouse, head of
household, dependents, exemptions, standard or itemized deduction, employer and wages, and so on) as
rules named after their subsections, and the arithmetic in `amount`, with a trace line per step.""",
    "python": """Turn the statutes in {d}/statute.md into a Python program {d}/model/tax.py, so that any case
under these statutes can be decided by writing it as JSON and running `python3 {d}/model/tax.py <case.json>`.
It prints a trace line per step, naming the subsection it applies, and ends with a line `= <tax in whole dollars>`.""",
}

TRANSLATE_COMMON = """

Cover the whole of the statutes, not only the situations in the examples: later, many different cases
(marriages, deaths, children and other relatives, dates and ages, incomes, wages paid to employees,
deductions, and so on) will be written in your input format by someone who did not write the model. Document
the input format in {d}/model/INPUT.md with an example.

{d}/train.json has 4 example cases with the correct tax; your model must reproduce them. Write each as
input in {d}/model/examples/ and check. Only the statutes count: apply nothing from outside them.
Work only inside {d}. When the model is complete and the examples pass, stop."""

CASE = """{d}/model holds a model of a set of tax statutes ({d}/statute.md). {how}
The input format is in {d}/model/INPUT.md. The model is read-only; do not change it.

Case:
{description}

Question: {question}

Write this case as input in {d}/case.json, run the model, and read its output against the case: check that
every fact of the case is represented and that each decision fits the statute. If the model cannot
represent something in the case, work out its effect from the statute yourself and say so in model_gap.
Answer with the tax in whole dollars."""

HOW = {"tribrach": "Run `{d}/model/why {d}/case.json` to decide a case (`facts` and `whynot <pred> args` help check it).",
       "python": "Run `python3 {d}/model/tax.py {d}/case.json` to decide a case."}


def rows(data, split):
    return list(csv.DictReader(open(Path(data) / "sara_numeric" / f"{split}.tsv"), delimiter="\t"))


def claude(prompt, cwd, model, schema=None, timeout=3600):
    cmd = ["claude", "-p", prompt, "--model", model, "--effort", "high", "--tools", TOOLS,
           "--allowedTools", TOOLS, "--permission-mode", "bypassPermissions", "--strict-mcp-config",
           "--mcp-config", '{"mcpServers":{}}', "--no-session-persistence", "--output-format", "json"]
    if schema:
        cmd += ["--json-schema", json.dumps(schema)]
    t0 = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, cwd=cwd, timeout=timeout)
        res = json.loads(p.stdout)
    except (subprocess.TimeoutExpired, json.JSONDecodeError):
        res = {"is_error": True}
    u = res.get("usage", {})
    return res, {"wall_s": round(time.time() - t0, 1), "output_tokens": u.get("output_tokens"),
                 "tokens_read": u.get("input_tokens", 0) + u.get("cache_read_input_tokens", 0) + u.get("cache_creation_input_tokens", 0),
                 "turns": res.get("num_turns"), "cost_usd_list": res.get("total_cost_usd")}


def translate(a):
    d = Path(a.work) / a.arm
    if d.exists():
        sys.exit(f"{d} exists")
    (d / "model").mkdir(parents=True)
    statute = rows(a.data, "train")[0]["statute"].replace("<br>", "\n")
    (d / "statute.md").write_text(statute)
    train = [{"description": r["description"], "question": r["question"], "tax": int(r["answer"].strip("$"))}
             for r in rows(a.data, "train")]
    (d / "train.json").write_text(json.dumps(train, indent=1))
    if a.arm == "tribrach":
        shutil.copytree(HERE / "lawkit", d / "model", dirs_exist_ok=True)
        lf = d / "model" / "lakefile.toml"
        lf.write_text(lf.read_text().replace("TRIBRACH_PATH", str(TRIBRACH)))
        subprocess.run([str(d / "model" / "why"), str(d / "model" / "example.json")], capture_output=True)
    prompt = (TRANSLATE[a.arm] + TRANSLATE_COMMON).format(d=d)
    res, stats = claude(prompt, d, a.model, timeout=7200)
    stats.update(arm=a.arm, model=a.model, phase="translate", is_error=res.get("is_error"))
    (d / "translate.json").write_text(json.dumps(stats, indent=1))
    print(json.dumps(stats))


def lock(path):
    for p in Path(path).rglob("*"):
        if p.is_file() and ".lake" not in p.parts:
            p.chmod(p.stat().st_mode & ~(stat.S_IWUSR | stat.S_IWGRP | stat.S_IWOTH))


def one_case(a, r):
    base = Path(a.work) / a.arm
    d = Path(a.work) / "runs" / a.arm / uuid.uuid4().hex[:10]
    d.mkdir(parents=True)
    shutil.copy(base / "statute.md", d / "statute.md")
    shutil.copytree(base / "model", d / "model", symlinks=True, ignore=shutil.ignore_patterns(".lake"))
    if (base / "model" / ".lake").exists():  # built once; shared, not copied
        (d / "model" / ".lake").symlink_to(base / "model" / ".lake")
    lock(d / "model")
    prompt = CASE.format(d=d, how=HOW[a.arm].format(d=d), description=r["description"], question=r["question"])
    res, stats = claude(prompt, d, a.model, schema=ANSWER, timeout=1800)
    out = res.get("structured_output") or {}
    gold = int(r["answer"].replace("$", "").replace(",", ""))
    pred = out.get("tax")
    stats.update(id=r["case id"], arm=a.arm, model=a.model, pred=pred, gold=gold, exact=pred == gold,
                 within_10pct=pred is not None and (abs(pred - gold) <= 0.1 * abs(gold) if gold else pred == 0),
                 model_gap=out.get("model_gap", ""), run_dir=str(d))
    return stats


def cases(a):
    out = HERE / "results" / f"once-{a.arm}-numeric-{a.model}.jsonl"
    done = {json.loads(l)["id"] for l in open(out)} if out.exists() else set()
    todo = [r for r in rows(a.data, "test") if r["case id"] not in done][:a.limit]
    with ThreadPoolExecutor(a.jobs) as ex, open(out, "a") as fh:
        for s in ex.map(lambda r: one_case(a, r), todo):
            fh.write(json.dumps(s) + "\n"); fh.flush()
            print(s["id"], s["pred"], s["gold"], s["exact"], s["model_gap"][:80], flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["translate", "cases"])
    ap.add_argument("--arm", choices=["tribrach", "python"], required=True)
    ap.add_argument("--data", required=True)
    ap.add_argument("--work", required=True)
    ap.add_argument("--model", default="claude-sonnet-5-5")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--limit", type=int)
    a = ap.parse_args()
    translate(a) if a.cmd == "translate" else cases(a)
