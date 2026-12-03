"""Plain baseline for SARA (via LegalBench): one `claude -p` call per case,
no tools, the statute and case in the prompt, the answer as JSON.

  python plain.py numeric|entailment --data DIR --out results/plain-<task>-<model>.jsonl [--model M] [--jobs 6]
"""
import argparse, csv, json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

csv.field_size_limit(10**9)

NUMERIC = {"type": "object", "properties": {"reasoning": {"type": "string"}, "tax": {"type": "integer"}},
           "required": ["reasoning", "tax"]}
ENTAIL = {"type": "object", "properties": {"reasoning": {"type": "string"},
          "answer": {"type": "string", "enum": ["Entailment", "Contradiction"]}}, "required": ["reasoning", "answer"]}


def prompt(task, row):
    statute = row["statute"].replace("<br>", "\n")
    if task == "numeric":
        return (f"Statutes:\n\n{statute}\n\nCase:\n{row['description']}\n\nQuestion: {row['question']}\n\n"
                "Apply only the statutes above to the case. Give the amount of tax in whole dollars.")
    return (f"Statute:\n\n{statute}\n\nCase:\n{row['description']}\n\nStatement: {row['question']}\n\n"
            "Does the statute, applied to the case, entail the statement or contradict it?")


def run(task, row, model):
    cmd = ["claude", "-p", prompt(task, row), "--model", model, "--effort", "high", "--tools", "",
           "--no-session-persistence", "--strict-mcp-config", "--mcp-config", '{"mcpServers":{}}',
           "--output-format", "json", "--json-schema", json.dumps(NUMERIC if task == "numeric" else ENTAIL)]
    t0 = time.time()
    for attempt in range(3):
        p = subprocess.run(cmd, capture_output=True, text=True, cwd="/tmp")
        try:
            res = json.loads(p.stdout)
            out = res.get("structured_output")
            if out is not None:
                break
        except json.JSONDecodeError:
            res, out = {}, None
        time.sleep(5 * (attempt + 1))
    gold = row["answer"]
    if task == "numeric":
        g = int(gold.replace("$", "").replace(",", ""))
        pred = (out or {}).get("tax")
        ok = pred == g
        near = pred is not None and abs(pred - g) <= 0.1 * abs(g) if g else pred == 0
        rec = {"pred": pred, "gold": g, "exact": ok, "within_10pct": near}
    else:
        pred = (out or {}).get("answer")
        rec = {"pred": pred, "gold": gold, "exact": pred == gold}
    u = res.get("usage", {})
    rec.update(id=row["case id"], wall_s=round(time.time() - t0, 1), output_tokens=u.get("output_tokens"),
               tokens_read=u.get("input_tokens", 0) + u.get("cache_read_input_tokens", 0) + u.get("cache_creation_input_tokens", 0),
               cost_usd_list=res.get("total_cost_usd"), reasoning=(out or {}).get("reasoning", "")[:4000])
    return rec


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("task", choices=["numeric", "entailment"])
    ap.add_argument("--data", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--model", default="claude-sonnet-5-5")
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--limit", type=int)
    a = ap.parse_args()
    rows = list(csv.DictReader(open(os.path.join(a.data, f"sara_{a.task}", "test.tsv")), delimiter="\t"))[:a.limit]
    done = set()
    if os.path.exists(a.out):
        done = {json.loads(l)["id"] for l in open(a.out)}
    rows = [r for r in rows if r["case id"] not in done]
    with ThreadPoolExecutor(a.jobs) as ex, open(a.out, "a") as fh:
        for rec in ex.map(lambda r: run(a.task, r, a.model), rows):
            fh.write(json.dumps(rec) + "\n"); fh.flush()
            print(rec["id"], rec["pred"], rec["gold"], rec["exact"], flush=True)
