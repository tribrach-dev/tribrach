"""Build and validate FeatBench task environments (Docker).

  python env.py build <repo>        build image fb-<slug> (deps for that repo)
  python env.py validate <id>...    check F2P fails before / passes with gold, P2P (touched files) passes
"""
import json, os, re, subprocess, sys, pathlib, shlex, tempfile

HERE = pathlib.Path(os.environ.get("FB_WORK", "/tmp/featbench"))  # clones, logs, CA copy
CODE = pathlib.Path(__file__).resolve().parent
TASKS = {t["instance_id"]: t for t in json.load(open(HERE / "candidates.json"))} if (HERE / "candidates.json").exists() else {}
BASE = "mirror.gcr.io/library/python:3.12"
ENV = ["--network", "host", "-e", f"HTTPS_PROXY={os.environ.get('HTTPS_PROXY','')}",
       "-e", f"NO_PROXY={os.environ.get('NO_PROXY','')}", "-e", "PIP_CERT=/ca.crt",
       "-e", "GIT_SSL_CAINFO=/ca.crt", "-e", "REQUESTS_CA_BUNDLE=/ca.crt", "-e", "SSL_CERT_FILE=/ca.crt",
       "-v", f"{HERE / 'ca.crt'}:/ca.crt:ro"]

# Tests run without the proxy (they need no network; some start local HTTP servers).
TEST_ENV = ["--network", "host", "-e", "SETUPTOOLS_SCM_PRETEND_VERSION=99.0.0"]
PYTEST_OPTS = "-o asyncio_default_fixture_loop_scope=function"

# Extra install steps per repo (run in /testbed after the clone).
RECIPES = {
    "conan-io/conan": "pip install -e . && pip install -r conans/requirements_dev.txt -r conans/requirements_server.txt",
    "koxudaxi/datamodel-code-generator": "pip install -e '.[all]' && pip install pytest pytest-mock freezegun pytest-benchmark inline-snapshot types-Jinja2 msgspec",
    "aiogram/aiogram": "(pip install -e '.[fast,redis,mongo,proxy,i18n,test]' || pip install -e '.[test]') && pip install pymongo motor",
    "ag2ai/faststream": "(pip install -e '.[testing]' || pip install -e '.[dev]') && pip install typer",
    "huggingface/smolagents": "pip install -e '.[test]'",
    "jpadilla/pyjwt": "pip install -e '.[tests,crypto]' || pip install -e '.[dev]'",
    "slackapi/bolt-python": "pip install -e . && (pip install -r requirements/testing.txt || true) && (pip install -r requirements/adapter.txt || true) && (pip install -r requirements/async.txt || true)",
    "projectmesa/mesa": "pip install -e '.[dev]'",
    "stanfordnlp/dspy": "pip install -e '.[dev]' || pip install -e '.[test_extras]'",
    "encode/starlette": "pip install -e '.[full]' && pip install -r requirements.txt",
    "modelcontextprotocol/python-sdk": "pip install -e '.[cli,ws]' && pip install pytest anyio pytest-xdist pytest-examples inline-snapshot pytest-flakefinder trio",
    "openai/openai-agents-python": "pip install -e '.[voice,viz]' && pip install pytest pytest-asyncio pytest-mock inline-snapshot fastapi httpx",
    "tox-dev/tox": "pip install -e '.[testing]' && pip install devpi-process flaky",
    "aws-cloudformation/cfn-lint": "pip install -e '.[full,graph,junit,sarif]' && pip install pytest defusedxml syrupy",
}


def slug(repo):
    return repo.replace("/", "__").lower()


def sh(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def clone(repo):
    d = HERE / "repos" / slug(repo)
    if not d.exists():
        d.parent.mkdir(exist_ok=True)
        r = sh(["git", "clone", "-q", f"https://github.com/{repo}.git", str(d)])
        if r.returncode:
            sys.exit(r.stderr)
    return d


def build(repo):
    d = clone(repo)
    commits = [t["base_commit"] for t in TASKS.values() if t["repo"] == repo]
    latest = max(commits, key=lambda c: int(sh(["git", "-C", str(d), "show", "-s", "--format=%ct", c]).stdout or 0))
    name = f"fb-{slug(repo)}"
    recipe = RECIPES.get(repo, "pip install -e '.[test]' || pip install -e '.[dev]' || pip install -e .")
    cname = name + "-build"
    sh(["docker", "rm", "-f", cname])
    date = sh(["git", "-C", str(d), "show", "-s", "--format=%cI", latest]).stdout.strip()
    pip = f"uv pip install --system -q --exclude-newer {date}"
    recipe = recipe.replace("pip install", pip)
    script = (f"set -e; cp -a /src /testbed; cd /testbed; git checkout -q -f {latest}; "
              f"pip install -q uv; {recipe}; {pip} pytest pytest-asyncio pytest-mock pytest-timeout")
    r = subprocess.run(["docker", "run", "--name", cname, *ENV, "-v", f"{d}:/src:ro", BASE, "bash", "-c", script],
                       capture_output=True, text=True, timeout=3000)
    print(r.stdout[-1500:], r.stderr[-3000:])
    if r.returncode:
        print("BUILD FAILED", repo); return 1
    sh(["docker", "commit", cname, name]); sh(["docker", "rm", "-f", cname])
    print("built", name)
    return 0


def diff_text(entries):
    out = []
    for p in entries:
        f, body = p["filename"], p.get("patch") or ""
        if p["status"] == "added":
            out.append(f"--- /dev/null\n+++ b/{f}\n{body}\n")
        elif p["status"] == "removed":
            out.append(f"--- a/{f}\n+++ /dev/null\n{body}\n")
        else:
            out.append(f"--- a/{f}\n+++ b/{f}\n{body}\n")
    return "".join(out)


def split_ids(s):
    if s is None:
        return []
    if isinstance(s, list):
        return s
    s = s.strip()
    if s.startswith("["):
        return json.loads(s)
    return [x.strip() for x in s.split(", ") if x.strip()]


def test_files(t):
    files = {i.split("::")[0] for i in split_ids(t["FAIL_TO_PASS"])}
    return sorted(files)


def run_tests(t, patches, extra_cmd=""):
    """Run the task's test files in a fresh container with the given diffs
    applied (in order); return {nodeid: outcome}, log."""
    with tempfile.TemporaryDirectory() as td:
        for k, p in enumerate(patches):
            pathlib.Path(td, f"{k}.diff").write_text(p)
        files = " ".join(shlex.quote(f) for f in test_files(t))
        apply = " && ".join(f"git apply --whitespace=nowarn --reject /p/{k}.diff" for k in range(len(patches))) or "true"
        script = (f"cd /testbed && git checkout -q -f {t['base_commit']} && git clean -qfdx -e '*.egg-info' >/dev/null; "
                  f"pip install -q -e . --no-deps >/dev/null 2>&1; {apply} && {extra_cmd} "
                  f"timeout 1500 python -m pytest -rA -q -p no:cacheprovider --timeout 300 {PYTEST_OPTS} {files} 2>&1 | tail -n 4000")
        r = subprocess.run(["docker", "run", "--rm", *TEST_ENV, "-v", f"{td}:/p:ro", f"fb-{slug(t['repo'])}", "bash", "-c", script],
                           capture_output=True, text=True, timeout=1800)
    log = r.stdout + r.stderr
    res = {}
    for m in re.finditer(r"^(PASSED|FAILED|ERROR|SKIPPED|XFAIL|XPASS) (\S+)", log, re.M):
        res.setdefault(m.group(2), m.group(1))
    return res, log


def outcome(res, tid):
    """A test id may name a parametrized test: it passes when every collected
    instance passes. None when nothing matching ran."""
    got = [o for k, o in res.items() if k == tid or k.startswith(tid + "[")]
    if not got:
        return None
    if any(o in ("FAILED", "ERROR") for o in got):
        return "FAILED"
    return "PASSED" if any(o in ("PASSED", "XPASS") for o in got) else "SKIPPED"


def grade(t, res):
    f2p = split_ids(t["FAIL_TO_PASS"])
    files = set(test_files(t))
    p2p = [i for i in split_ids(t["PASS_TO_PASS"]) if i.split("::")[0] in files]
    f2p_ok = [i for i in f2p if outcome(res, i) == "PASSED"]
    p2p_bad = [i for i in p2p if outcome(res, i) == "FAILED"]
    return {"f2p": len(f2p), "f2p_pass": len(f2p_ok), "p2p": len(p2p), "p2p_fail": len(p2p_bad),
            "resolved": len(f2p_ok) == len(f2p) and not p2p_bad, "p2p_failed_ids": p2p_bad[:10]}


def validate(iid):
    t = TASKS[iid]
    tp, gp = diff_text(t["test_patch"]), diff_text(t["patch"])
    before, _ = run_tests(t, [tp])
    after, log = run_tests(t, [tp, gp])
    gb, ga = grade(t, before), grade(t, after)
    ok = gb["f2p_pass"] < gb["f2p"] and ga["resolved"]
    print(json.dumps({"id": iid, "valid": ok, "before": gb, "after": ga}), flush=True)
    if not ok:
        pathlib.Path(HERE / "logs").mkdir(exist_ok=True)
        (HERE / "logs" / f"{iid}.log").write_text(log)
    return ok


if __name__ == "__main__":
    cmd, *rest = sys.argv[1:]
    if cmd == "build":
        sys.exit(build(rest[0]))
    if cmd == "validate":
        for i in rest or list(TASKS):
            validate(i)
