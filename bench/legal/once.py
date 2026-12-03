"""State the statute once, then decide each case with it.

  python once.py translate --arm tribrach|python --data DIR --work WORK [--model M]
  python once.py cases     --arm tribrach|python --data DIR --work WORK [--model M] [--jobs 4] [--limit N]
  python once.py maintain  --arm tribrach|python --data DIR --work WORK      (then cases --fixed)

  --rep K selects the K-th independent translation (default 1).

`translate` runs one headless Claude Code session that turns the SARA statute
into a model: a Tribrach project (rules with why trees plus an amount with a
trace, see lawkit/README.md) or, as the control, a Python calculator. It sees
the statute and LegalBench's 4 training cases with their answers, never the
test cases.

`cases` then runs one fresh session per test case in a copy of that model,
made read-only. The session writes the case as input, runs the model, checks
the output against the case, and answers. A case the model cannot represent
is answered as well as the session can, and noted.

`maintain` gives one session the notes those case sessions left (never the
answers) and lets it fix the model, as a maintainer acting on user reports
would. The cases are then run again on the fixed model.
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


def name(a, fixed=None):
    """Folder and results name: the arm, `-r<k>` for translations after the first,
    and `-m1` after the maintenance round."""
    fixed = a.fixed if fixed is None else fixed
    return a.arm + (f"-r{a.rep}" if a.rep > 1 else "") + ("-m1" if fixed else "")


def results_file(a, fixed=None):
    return HERE / "results" / f"once-{name(a, fixed)}-numeric-{a.model}.jsonl"


MAINTAIN = """{d}/model is a model of the tax statutes in {d}/statute.md ({how_short}). It was used to decide
{n} cases. Each case was decided in a separate session that could not change the model, and that session left
a note when it found the model unable to represent the case, or when it doubted one of the model's readings of
the statute. The notes are in {d}/notes.json (no correct answers are known for these cases).

Read the notes, group them, and for each group decide from the statute alone whether the model is wrong or
incomplete. Fix what is wrong or missing, keep {d}/model/INPUT.md current, and keep the 4 examples in
{d}/train.json reproducing (inputs in {d}/model/examples/). Do not change readings the notes do not give you a
reason to doubt. Write {d}/model/CHANGES.md: each change, the notes behind it and the subsection. Work only
inside {d}. Stop when done."""

HOW_SHORT = {"tribrach": "a Tribrach project; `./why <case.json>` decides a case, see README.md",
             "python": "`python3 tax.py <case.json>` decides a case"}


def maintain(a):
    src, d = Path(a.work) / name(a, False), Path(a.work) / name(a, True)
    if d.exists():
        sys.exit(f"{d} exists")
    shutil.copytree(src, d, symlinks=True, ignore=shutil.ignore_patterns(".lake"))
    notes = [{"case": json.loads(l)["id"], "note": json.loads(l)["model_gap"]}
             for l in open(results_file(a, False)) if json.loads(l)["model_gap"].strip()]
    (d / "notes.json").write_text(json.dumps(notes, indent=1))
    if a.arm == "tribrach":
        subprocess.run([str(d / "model" / "why"), str(d / "model" / "example.json")], capture_output=True)
    prompt = MAINTAIN.format(d=d, how_short=HOW_SHORT[a.arm], n=96)
    res, stats = claude(prompt, d, a.model, timeout=7200)
    stats.update(arm=a.arm, rep=a.rep, model=a.model, phase="maintain", notes=len(notes), is_error=res.get("is_error"))
    (d / "maintain.json").write_text(json.dumps(stats, indent=1))
    print(json.dumps(stats))


def translate(a):
    d = Path(a.work) / name(a, False)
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
    stats.update(arm=a.arm, rep=a.rep, model=a.model, phase="translate", is_error=res.get("is_error"))
    (d / "translate.json").write_text(json.dumps(stats, indent=1))
    print(json.dumps(stats))


def lock(path):
    for p in Path(path).rglob("*"):
        if p.is_file() and ".lake" not in p.parts:
            p.chmod(p.stat().st_mode & ~(stat.S_IWUSR | stat.S_IWGRP | stat.S_IWOTH))


def one_case(a, r):
    base = Path(a.work) / name(a)
    d = Path(a.work) / "runs" / name(a) / uuid.uuid4().hex[:10]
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
    stats.update(id=r["case id"], arm=a.arm, rep=a.rep, fixed=a.fixed, model=a.model, pred=pred, gold=gold, exact=pred == gold,
                 within_10pct=pred is not None and (abs(pred - gold) <= 0.1 * abs(gold) if gold else pred == 0),
                 model_gap=out.get("model_gap", ""), run_dir=str(d))
    return stats


def cases(a):
    out = results_file(a)
    done = {json.loads(l)["id"] for l in open(out)} if out.exists() else set()
    todo = [r for r in rows(a.data, "test") if r["case id"] not in done][:a.limit]
    with ThreadPoolExecutor(a.jobs) as ex, open(out, "a") as fh:
        for s in ex.map(lambda r: one_case(a, r), todo):
            fh.write(json.dumps(s) + "\n"); fh.flush()
            print(s["id"], s["pred"], s["gold"], s["exact"], s["model_gap"][:80], flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["translate", "cases", "maintain"])
    ap.add_argument("--arm", choices=["tribrach", "python"], required=True)
    ap.add_argument("--data", required=True)
    ap.add_argument("--work", required=True)
    ap.add_argument("--model", default="claude-sonnet-5-5")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--limit", type=int)
    ap.add_argument("--rep", type=int, default=1, help="which translation (1, 2, 3...)")
    ap.add_argument("--fixed", action="store_true", help="cases: use the model after the maintenance round")
    a = ap.parse_args()
    {"translate": translate, "cases": cases, "maintain": maintain}[a.cmd](a)
