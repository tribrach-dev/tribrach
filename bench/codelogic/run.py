"""code-logic-bench: plain prompting, Claude Code with tools, and Claude Code with a Tribrach model.

  python3 run.py answer --arm plain|tools|tribrach --bench DIR [--jobs 4] [--only a,b]
  python3 run.py judge  --arm ARM --bench DIR        (ARM may also be a published answer model, to calibrate)
  python3 run.py score  --bench DIR

DIR is a checkout of github.com/imandra-ai/code-logic-bench (MIT). Its
examples are copied to $CLB_WORK/examples; our answers and judgements go
there, never into DIR.

Answers. `plain` sends the bench's own prompt (generate_llm_answers.py) with
no tools, like the published LLM-only runs. `tools` runs a Claude Code
session in a folder holding only model.py, so it can run and test the code.
`tribrach` is the same plus kit/: the session writes the function as a
Tribrach model and answers from it (scan, why/whynot, proofs).

Judging uses the bench's own judge prompt, schema and score formulas
(generate_metrics.py, imported unchanged), with the judge model reached
through `claude -p` instead of OpenRouter. Scoring is the bench's own
aggregate_metrics.py over our copy.
"""
import argparse, asyncio, json, os, shutil, subprocess, sys, time, types
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime
from pathlib import Path

import yaml

HERE = Path(__file__).resolve().parent
WORK = Path(os.environ.get("CLB_WORK", "/tmp/clb-work"))
TRIBRACH = os.environ.get("CLB_TRIBRACH", "/opt/tribrach")
TOOLS = "Bash,Read,Grep,Glob,Write,Edit"
ANSWER_MODEL = "claude-sonnet-5-5"
JUDGE_MODEL = "claude-haiku-5-5"


def claude(prompt, schema, model, cwd=None, tools="", effort="high", timeout=3600):
    cmd = ["claude", "-p", prompt, "--model", model, "--effort", effort, "--tools", tools,
           "--strict-mcp-config", "--mcp-config", '{"mcpServers":{}}', "--no-session-persistence",
           "--output-format", "json", "--json-schema", json.dumps(schema)]
    if tools:
        cmd += ["--allowedTools", tools, "--permission-mode", "bypassPermissions"]
    t0 = time.time()
    env = dict(os.environ, PATH=f"{Path.home()}/.elan/bin:" + os.environ["PATH"])
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, cwd=cwd or WORK, timeout=timeout, env=env)
        res = json.loads(p.stdout)
    except (subprocess.TimeoutExpired, json.JSONDecodeError):
        res = {"is_error": True}
    u = res.get("usage", {})
    stats = {"wall_s": round(time.time() - t0, 1), "turns": res.get("num_turns"), "cost_usd_list": res.get("total_cost_usd"),
             "tokens_read": u.get("input_tokens", 0) + u.get("cache_read_input_tokens", 0) + u.get("cache_creation_input_tokens", 0),
             "output_tokens": u.get("output_tokens"), "is_error": res.get("is_error")}
    return res.get("structured_output"), stats


def load_bench(bench):
    """Import the bench's scripts unchanged, with pydantic_ai's Agent replaced by `claude -p`."""
    class Agent:
        def __init__(self, model, output_type):
            self.model, self.output_type = model, output_type

        async def run(self, prompt):
            schema = self.output_type.model_json_schema()
            out, stats = await asyncio.to_thread(claude, prompt, schema, self.model, None, "", "medium")
            if out is None:
                raise RuntimeError(f"no structured output from {self.model}: {stats}")
            return types.SimpleNamespace(output=self.output_type.model_validate(out))

    stub = types.ModuleType("pydantic_ai"); stub.Agent = Agent
    for name in ["pydantic_ai.models", "pydantic_ai.models.openrouter", "pydantic_ai.providers",
                 "pydantic_ai.providers.openrouter"]:
        sys.modules[name] = types.ModuleType(name)
    sys.modules["pydantic_ai.models.openrouter"].OpenRouterModel = lambda name, provider=None: name
    sys.modules["pydantic_ai.providers.openrouter"].OpenRouterProvider = lambda api_key=None: None
    sys.modules["pydantic_ai"] = stub
    dotenv = types.ModuleType("dotenv"); dotenv.load_dotenv = lambda *a, **k: None; sys.modules["dotenv"] = dotenv
    sys.path.insert(0, str(bench))
    import generate_llm_answers, generate_metrics, aggregate_metrics
    for mod in (generate_llm_answers, generate_metrics, aggregate_metrics):
        if hasattr(mod, "mk_model"):
            mod.mk_model = lambda name: name  # the model name goes to `claude -p`; no OpenRouter key
        if hasattr(mod, "examples_dir"):
            mod.examples_dir = WORK / "examples"
    aggregate_metrics.output_dir = WORK / "analysis"
    return generate_llm_answers, generate_metrics, aggregate_metrics


def copy_examples(bench):
    dst = WORK / "examples"
    if dst.exists():
        return dst
    for ex in sorted((Path(bench) / "examples").iterdir()):
        if (ex / "questions.yaml").exists():
            (dst / ex.name).mkdir(parents=True)
            for f in ["model.py", "questions.yaml", "answer_CL.yaml", "answer_LLM.yaml"]:
                if (ex / f).exists():
                    shutil.copy(ex / f, dst / ex.name / f)
    return dst


def bench_prompt(ex):
    """The bench's own prompt, as generate_llm_answers.ask_llm builds it."""
    q = yaml.safe_load((ex / "questions.yaml").read_text())
    qs = "\n".join(f"Q{i}: {q['questions'][f'q{i}']}" for i in range(1, 4))
    ctx = f"Model name: {q['model']}\nCore function: {q['core_function']}\nDescription: {q['description']}\n"
    return f"""
You are an expert code analyst. Your task is to analyze the following model definition and answer the questions:

Context:
{ctx}

Questions:
{qs}

Model definition:
{(ex / 'model.py').read_text()}
"""


EXTRA = {
    "tools": """
The same code is in {d}/model.py, and you can run it (python3). Check your answers by running the code:
work out the scenarios and thresholds from the code, and test your conclusions on concrete inputs,
including the boundaries. Work only inside {d}.""",
    "tribrach": """
The same code is in {d}/model.py, and you can run it (python3). {d}/kit is a Lean project with Tribrach;
read {d}/kit/README.md first. Write the core function as a Tribrach model in the kit (replace its example),
check it against the Python on concrete inputs, and answer from the model: scan the inputs around every
threshold for the scenarios, use ./why and whynot for "can this happen" questions, and prove or refute
the properties asked about with Lean theorems. Say in each answer which of these it rests on. Work only
inside {d}.""",
}


def answer_one(arm, ex, gla):
    out_schema = gla.Answers.model_json_schema()
    prompt = bench_prompt(ex)
    cwd, tools = None, ""
    if arm != "plain":
        d = WORK / "runs" / arm / ex.name
        if d.exists():
            shutil.rmtree(d)
        d.mkdir(parents=True)
        shutil.copy(ex / "model.py", d / "model.py")
        if arm == "tribrach":
            shutil.copytree(HERE / "kit", d / "kit")
            lf = d / "kit" / "lakefile.toml"
            lf.write_text(lf.read_text().replace("TRIBRACH_PATH", TRIBRACH))
            subprocess.run(["lake", "build"], cwd=d / "kit", capture_output=True,
                           env=dict(os.environ, PATH=f"{Path.home()}/.elan/bin:" + os.environ["PATH"]))
        prompt += EXTRA[arm].format(d=d)
        cwd, tools = d, TOOLS
    out, stats = claude(prompt, out_schema, ANSWER_MODEL, cwd=cwd, tools=tools)
    return {"example": ex.name, "arm": arm, **stats, "answers": out}


def answer(a):
    gla, _, _ = load_bench(a.bench)
    exs = sorted(copy_examples(a.bench).iterdir())
    if a.only:
        exs = [e for e in exs if e.name in a.only.split(",")]
    out = HERE / "results" / f"answers-{a.arm}.jsonl"
    out.parent.mkdir(exist_ok=True)
    done = {json.loads(l)["example"] for l in open(out)} if out.exists() else set()
    todo = [e for e in exs if e.name not in done]
    with ThreadPoolExecutor(a.jobs) as pool, open(out, "a") as fh:
        for r in pool.map(lambda e: answer_one(a.arm, e, gla), todo):
            fh.write(json.dumps(r) + "\n"); fh.flush()
            print(r["example"], r["wall_s"], r["cost_usd_list"], r["answers"] is not None, flush=True)


def label(arm):
    return f"{ANSWER_MODEL}/{arm}"


def judge(a):
    _, gm, _ = load_bench(a.bench)
    exs = copy_examples(a.bench)
    published = not (HERE / "results" / f"answers-{a.arm}.jsonl").exists()
    name = a.arm if published else label(a.arm)
    if not published:
        for l in open(HERE / "results" / f"answers-{a.arm}.jsonl"):
            r = json.loads(l)
            if not r["answers"]:
                continue
            p = exs / r["example"] / "answer_LLM.yaml"
            have = yaml.safe_load(p.read_text()) if p.exists() else []
            if any(e.get("model") == name for e in have or []):
                continue
            ans = r["answers"]
            gm.append_to_yaml_atomic(p, {"model": name, "timestamp": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                                         **{f"q{i}": {"answer": ans[f"q{i}_answer"], "reasoning": ans[f"q{i}_reasoning"]}
                                            for i in range(1, 4)}})
    todo = [e for e in sorted(exs.iterdir()) if not gm.has_existing_evaluation(e, name, JUDGE_MODEL)
            and any(x.get("model") == name for x in yaml.safe_load((e / "answer_LLM.yaml").read_text()) or [])]

    def one(e):
        try:
            asyncio.run(gm.eval_one_answer(e, name, JUDGE_MODEL))
        except Exception as err:  # a judge failure leaves that example unjudged; rerun judge to retry
            print(f"judge failed on {e.name}: {err}", flush=True)
    with ThreadPoolExecutor(a.jobs) as pool:
        list(pool.map(one, todo))


def score(a):
    _, _, am = load_bench(a.bench)
    df = am.aggregate_metrics()
    import polars as pl
    agg = (df.group_by(["answer_model", "project", "question", "metric"]).agg(pl.col("score").mean())
             .group_by(["answer_model", "metric"]).agg(pl.col("score").mean(), pl.len().alias("n")))
    rows = sorted(agg.iter_rows(named=True), key=lambda r: (r["metric"], r["answer_model"]))
    out = {f"{r['answer_model']}|{r['metric']}": {"score": round(r["score"], 4), "n": r["n"]} for r in rows}
    (HERE / "results" / "scores.json").write_text(json.dumps(out, indent=1))
    for k, v in out.items():
        print(k, v)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["answer", "judge", "score"])
    ap.add_argument("--arm")
    ap.add_argument("--bench", required=True)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--only")
    a = ap.parse_args()
    {"answer": answer, "judge": judge, "score": score}[a.cmd](a)
