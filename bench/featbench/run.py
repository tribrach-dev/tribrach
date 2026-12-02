"""Run Claude Code on FeatBench tasks, plain or spec-first, and grade them.

  FB_WORK=... python run.py run --model claude-sonnet-5-5 --arms plain,spec --reps 1 [--ids ...]
  FB_WORK=... python run.py summarize

Each run is a fresh headless session in a new folder holding the repository
at the task's base commit (a one-commit history, so later commits can't be
read), plus `envtest`, which runs pytest in the task's container. The spec arm
also gets `spec/`, a SpecKit project (Tribrach rules and `./why`). The diff
the session leaves is graded in a fresh container with the task's hidden
tests (FAIL_TO_PASS, and PASS_TO_PASS in the same test files).
"""
import argparse, datetime as dt, json, os, pathlib, re, shlex, shutil, statistics, subprocess, sys, time, uuid

import env

CODE = pathlib.Path(__file__).resolve().parent
WORK = env.HERE
RESULTS = CODE / "results"
TRIBRACH = pathlib.Path(os.environ.get("FB_TRIBRACH", "/opt/tribrach"))
TOOLS = "Bash,Read,Grep,Glob,Write,Edit"

PLAIN = """You are working in a Python repository: {repo}. Implement this feature request:

<request>
{request}
</request>

`{run}/envtest <pytest args>` runs pytest in a container that has the project's dependencies (the plain `python` here does not have them), for example `{run}/envtest tests/test_x.py -q`. Add or update tests as you see fit.
{extra}
Work only inside {run}. Do not ask questions; when something is unclear, choose the most plausible reading. When you are done, stop: the changes in {repo} are the result."""

SPEC = """
Before you change any code, write the requested behaviour as a Tribrach specification in {run}/spec (read {run}/spec/README.md first):
encode the situations the request covers, write rules for its decisions, and list cases in spec/cases.json, including combinations of conditions and defaults the request does not settle explicitly. Run `{run}/spec/why table` and check every decision. Where the request leaves a case open, decide it the way the request most plausibly intends and give the case a note. Then implement the code so that it agrees with the table, and turn the table's cases into tests.
"""


def make_run_dir(t, arm):
    run = WORK / "w" / uuid.uuid4().hex[:12]
    repo = run / "repo"
    repo.mkdir(parents=True)
    src = WORK / "repos" / env.slug(t["repo"])
    arc = subprocess.run(["git", "-C", str(src), "archive", t["base_commit"]], capture_output=True, check=True)
    subprocess.run(["tar", "-x", "-C", str(repo)], input=arc.stdout, check=True)
    g = ["git", "-C", str(repo), "-c", "user.name=bench", "-c", "user.email=bench@example.invalid"]
    subprocess.run(g + ["init", "-q"], check=True)
    subprocess.run(g + ["add", "-A"], check=True)
    subprocess.run(g + ["commit", "-q", "-m", "base"], check=True)
    image = f"fb-{env.slug(t['repo'])}"
    (run / "envtest").write_text(
        "#!/bin/sh\n"
        f'exec docker run --rm {" ".join(env.TEST_ENV)} '
        f'-v "{repo}:/testbed" -w /testbed {image} bash -c '
        f'\'pip install -q -e . --no-deps >/dev/null 2>&1; python -m pytest -p no:cacheprovider {env.PYTEST_OPTS} "$@"\' envtest "$@"\n')
    (run / "envtest").chmod(0o755)
    if arm == "spec":
        shutil.copytree(CODE / "speckit", run / "spec")
        lf = run / "spec" / "lakefile.toml"
        lf.write_text(lf.read_text().replace("TRIBRACH_PATH", str(TRIBRACH)))
        subprocess.run(["./why", "table"], cwd=run / "spec", capture_output=True)  # warm the build
    return run, repo


def prompt(t, arm, run, repo):
    extra = SPEC.format(run=run) if arm == "spec" else ""
    return PLAIN.format(repo=repo, request=t["problem_statement"].strip(), run=run, extra=extra)


def turn_stats(lines, model):
    ctx, tools, cmds, result = [], 0, [], None
    for raw in lines:
        try:
            ev = json.loads(raw)
        except json.JSONDecodeError:
            continue
        if ev.get("type") == "assistant":
            u = ev.get("message", {}).get("usage", {})
            ctx.append(u.get("input_tokens", 0) + u.get("cache_creation_input_tokens", 0) + u.get("cache_read_input_tokens", 0))
            for b in ev.get("message", {}).get("content", []):
                if b.get("type") == "tool_use":
                    tools += 1
                    cmds.append(str(b.get("input", {}).get("command") or ""))
        elif ev.get("type") == "result":
            result = ev
    mu = (result or {}).get("modelUsage", {})
    return {"requests": len(ctx), "context_end": ctx[-1] if ctx else None, "context_sum": sum(ctx),
            "output_tokens": sum(v.get("outputTokens", 0) for k, v in mu.items() if k.startswith(model)),
            "tool_calls": tools, "why_calls": sum(len(re.findall(r"spec/why\b|\./why\b", c)) for c in cmds),
            "envtest_calls": sum(c.count("envtest") for c in cmds),
            "cost_usd_list": (result or {}).get("total_cost_usd"), "is_error": (result or {}).get("is_error", True)}


def agent_diff(t, repo):
    """The session's change, without edits to the files the hidden tests replace."""
    hidden = {p["filename"] for p in t["test_patch"]}
    g = ["git", "-C", str(repo)]
    subprocess.run(g + ["add", "-A"], check=True)
    for f in hidden:
        subprocess.run(g + ["reset", "-q", "HEAD", "--", f], capture_output=True)
    d = subprocess.run(g + ["diff", "--cached", "HEAD"], capture_output=True, text=True).stdout
    return d, sorted(hidden)


def run_one(t, arm, model, effort, rep, timeout):
    run, repo = make_run_dir(t, arm)
    p = prompt(t, arm, run, repo)
    cmd = ["claude", "-p", p, "--model", model, "--effort", effort, "--output-format", "stream-json", "--verbose",
           "--permission-mode", "bypassPermissions", "--tools", TOOLS, "--allowedTools", TOOLS,
           "--strict-mcp-config", "--mcp-config", '{"mcpServers":{}}']
    t0 = time.time()
    try:
        out = subprocess.run(cmd, cwd=repo, capture_output=True, text=True, timeout=timeout).stdout
        timed_out = False
    except subprocess.TimeoutExpired as e:
        out = e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
        timed_out = True
    wall = round(time.time() - t0, 1)
    st = turn_stats(out.splitlines(), model)
    diff, _ = agent_diff(t, repo)
    res, log = env.run_tests(t, [diff, env.diff_text(t["test_patch"])] if diff.strip() else [env.diff_text(t["test_patch"])])
    g = env.grade(t, res)
    stamp = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%S")
    run_id = f"{t['instance_id']}.{arm}.{model}.{rep}.{stamp}"
    (WORK / "transcripts").mkdir(exist_ok=True)
    (WORK / "transcripts" / f"{run_id}.jsonl").write_text(out)
    (WORK / "diffs").mkdir(exist_ok=True)
    (WORK / "diffs" / f"{run_id}.diff").write_text(diff)
    (WORK / "gradelogs").mkdir(exist_ok=True)
    (WORK / "gradelogs" / f"{run_id}.log").write_text(log[-200000:])
    spec_files = {}
    if arm == "spec":
        for f in ("Spec.lean", "cases.json"):
            fp = run / "spec" / f
            spec_files[f] = fp.read_text()[:20000] if fp.exists() else None
    rec = {"run_id": run_id, "task": t["instance_id"], "repo": t["repo"], "arm": arm, "model": model, "effort": effort,
           "rep": rep, "timed_out": timed_out, "wall_s": wall, "diff_lines": diff.count("\n"), **st, **g,
           "spec_written": arm == "spec" and spec_files.get("Spec.lean") is not None
           and "ticket refunds" not in (spec_files.get("Spec.lean") or ""),
           "spec_files": spec_files}
    RESULTS.mkdir(exist_ok=True)
    with open(RESULTS / f"runs-{model}.jsonl", "a") as fh:
        fh.write(json.dumps(rec) + "\n")
    shutil.rmtree(run, ignore_errors=True)
    return rec


def tasks(ids=None):
    ok = [json.loads(l) for l in open(WORK / "validate.jsonl") if l.strip()]
    valid = [r["id"] for r in ok if r.get("valid")]
    chosen = json.loads((CODE / "tasks.json").read_text()) if (CODE / "tasks.json").exists() else valid
    chosen = [i for i in chosen if i in valid]
    if ids:
        chosen = [i for i in chosen if i in ids]
    return [env.TASKS[i] for i in chosen]


def cmd_run(a):
    out = RESULTS / f"runs-{a.model}.jsonl"
    done = set()
    if out.exists():
        done = {(r["task"], r["arm"], r["rep"]) for r in map(json.loads, out.read_text().splitlines()) if r}
    arms = a.arms.split(",")
    ts = tasks(a.ids.split(",") if a.ids else None)
    for rep in range(1, a.reps + 1):
        for k, t in enumerate(ts):
            order = arms if (k + rep) % 2 else list(reversed(arms))
            for arm in order:
                if (t["instance_id"], arm, rep) in done:
                    continue
                r = run_one(t, arm, a.model, a.effort, rep, a.timeout)
                print(f"{t['instance_id']:44} {arm:6} rep{rep} resolved={r['resolved']} f2p={r['f2p_pass']}/{r['f2p']} "
                      f"p2p_fail={r['p2p_fail']} out={r['output_tokens']} ctx_sum={r['context_sum']} why={r['why_calls']} "
                      f"diff={r['diff_lines']} t={r['wall_s']}s${r['cost_usd_list']}", flush=True)


def cmd_summarize(a):
    runs = [json.loads(l) for p in RESULTS.glob("runs-*.jsonl") for l in p.read_text().splitlines() if l.strip()]
    lines = ["# FeatBench pilot results", "", "Generated by `python run.py summarize`.", "",
             "| Model | Arm | Runs | Resolved | F2P all pass | P2P broken | Output tokens | Tokens read | Tool calls | List-price cost |",
             "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"]
    med = lambda xs: statistics.median([x for x in xs if x is not None]) if any(x is not None for x in xs) else 0
    for m in sorted({r["model"] for r in runs}):
        for arm in ("plain", "spec"):
            rs = [r for r in runs if r["model"] == m and r["arm"] == arm]
            if not rs:
                continue
            lines.append(f"| {m} | {arm} | {len(rs)} | {sum(r['resolved'] for r in rs)} | "
                         f"{sum(r['f2p_pass'] == r['f2p'] for r in rs)} | {sum(r['p2p_fail'] > 0 for r in rs)} | "
                         f"{med([r['output_tokens'] for r in rs]):,.0f} | {med([r['context_sum'] for r in rs]):,.0f} | "
                         f"{med([r['tool_calls'] for r in rs]):.0f} | ${sum(r['cost_usd_list'] or 0 for r in rs):.2f} |")
    by = {}
    for r in runs:
        by.setdefault(r["task"], {}).setdefault(r["arm"], []).append(r["resolved"])
    lines += ["", "| Task | plain | spec |", "| --- | --- | --- |"]
    for tid in sorted(by):
        cell = lambda a: "".join("✓" if x else "✗" for x in by[tid].get(a, [])) or "-"
        lines.append(f"| {tid} | {cell('plain')} | {cell('spec')} |")
    (RESULTS / "RESULTS.md").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--model", required=True)
    r.add_argument("--effort", default="high")
    r.add_argument("--arms", default="plain,spec")
    r.add_argument("--reps", type=int, default=1)
    r.add_argument("--ids", default="")
    r.add_argument("--timeout", type=int, default=2400)
    sub.add_parser("summarize")
    a = ap.parse_args()
    return {"run": cmd_run, "summarize": cmd_summarize}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
