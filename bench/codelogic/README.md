# code-logic-bench: does a Tribrach model help answer questions about code?

[code-logic-bench](https://github.com/imandra-ai/code-logic-bench) (MIT) has
50 Python decision functions, each with 3 questions:
- **Q1:** how many scenarios are there, and which thresholds decide them?
- **Q2:** can some condition ever lead to some outcome?
- **Q3:** can a safety property be violated?

An LLM judge scores each answer on 7 metrics against the answers of Imandra's
CodeLogician (ImandraX region decomposition and verification). The paper
(arXiv 2601.11840) reports LLM-only scores of about 0.53 to 0.60, and says
CodeLogician answers are 41 to 47 points better.

## Arms

All arms are Sonnet 5.5 at effort high, run through `claude -p` on a Claude
plan.

- **plain**: the bench's own prompt (`generate_llm_answers.py`), with no
  tools. This is how the published LLM-only rows were made.
- **tools**: a Claude Code session in a folder holding only `model.py`. It
  can run and test the code. This is the control: part of any gain from a
  tool arm is just being able to run the code.
- **tribrach**: the same, plus `kit/`, a Lean project with Tribrach. The
  session writes the function as rules, one per branch, each with a why
  tree. It scans the inputs around every threshold for distinct scenarios,
  uses `./why` and `whynot` for "can this happen", and proves or refutes the
  properties as Lean theorems. See `kit/README.md`.

The sessions see neither the reference answers nor the bench's IML models.

## Judging

- **Unchanged from the bench:** the judge prompt, output schema and score
  formulas (imported from `generate_metrics.py`), and the aggregation
  (`aggregate_metrics.py`).
- **Changed:** the judge model. It is Haiku 5.5 through `claude -p`, instead
  of the bench's four OpenRouter judges, which would need an API key.
- **Calibration:** to check the judge, I re-judged the bench's published
  Sonnet 4.5 answers. Against the four published judges' average, Haiku 5.5
  is:
  - within 0.09 on control flow, coverage, thresholds, direction and edge
    cases;
  - 0.07 lower on state space;
  - 0.42 lower on outcome precision (0.21 against 0.62).
- Compare arms only under the same judge (the columns below). Don't compare
  them with the published table.

## Results (Dec 4, 2026; one answer per arm per example)

| Metric | Sonnet 4.5 (published answers) | plain | tools | tribrach |
| --- | ---: | ---: | ---: | ---: |
| control flow understanding | 0.647 | **0.898** | 0.852 | 0.865 |
| coverage completeness | 0.476 | **0.598** | 0.563 | 0.585 |
| decision boundary clarity | 0.753 | 0.856 | 0.845 | **0.866** |
| direction accuracy | 0.715 | **0.866** | 0.819 | **0.866** |
| edge case detection | 0.638 | 0.850 | 0.866 | **0.867** |
| outcome precision | 0.205 | 0.279 | **0.332** | 0.299 |
| state space estimation | 0.163 | 0.172 | 0.125 | **0.181** |
| **mean of the 7** | 0.514 | 0.646 | 0.629 | **0.647** |
| cost per example (list) | | $0.06 | $0.08 | $0.39 |
| median time | | 25 s | 28 s | 146 s |

### What the results show

- **The newer model gains more than any tool does.** Sonnet 5.5 plain
  scores 0.646 against 0.514 for Sonnet 4.5's published answers, under the
  same judge.
- **Neither tools nor Tribrach adds anything measurable.** The three arms
  are within 0.02 of each other. That is within one judge's noise on one run
  per example. Tribrach costs 6.5 times as much as plain.
- **The scenario-count metrics measure agreement with ImandraX's
  decomposition, not correctness.** The reference count is the number of
  regions ImandraX splits a function into, for example "1899 scenarios" for
  a function with 5 outcomes. Edge-case and threshold scores are also divided
  by the decomposition's totals. No arm can match those numbers without
  ImandraX. Q1's direction score is 0.25 in most examples for every arm.
- **Some reference answers look wrong.** On several yes/no questions, all
  three Sonnet 5.5 arms disagree with the reference, with a concrete
  counterexample, and the judge marks them wrong.
  - In `distributed_virtual_power_controller` Q3 ("Can Emergency + Battery
    violate the Discharge property?"), the reference says "PROVEN - cannot be
    violated". But `model.py` checks the dead zone first: with SOC 48 to 52
    and price 18 to 22, it returns MAINTAIN before the emergency override.
    The Tribrach arm found this, and I confirmed it by reading the code.
  - In `tls_handshake_protocol` Q3, the reference says the property always
    holds. But the function takes `resumption_policy_ok` as an input, so a
    caller passing `true` at level 4 gets a resumed session without forward
    secrecy. The reference's answer holds only if the caller always derives
    that flag from `resumption_allowed_by_policy`.
  - `dynamic_pricing_engine` Q2 and `dynamic_cross_docking_operations` Q2
    are the same kind of disagreement. I haven't checked those by hand.

### What this does and does not show

- One run per arm and example, scored by one judge. Differences under about
  0.05 are noise.
- These functions are short: one function, a few hundred lines, no state
  across calls. Plain reading already gets most yes/no questions right. A
  checked model would matter more where reading fails: longer functions,
  several interacting functions, or state that evolves over calls.
- The benchmark compares answers with one tool's output, so it rewards that
  tool's framing (region counts) and copies its mistakes. For a fair
  comparison, the reference answers should be checked against the Python
  itself.
- All 50 Tribrach models contain at least one theorem and no `sorry`. Their
  proofs are about the agent's Lean model, which it checked against the
  Python on concrete inputs, not about the Python itself.

## Files

- `run.py`: `answer`, `judge` and `score`. It imports the bench's scripts
  unchanged, and routes their model calls through `claude -p`.
- `kit/`: the Tribrach arm's starting project and guide.
- `results/answers-<arm>.jsonl`: each example's answers, tokens, time and
  list-price cost.
- `results/judgements.jsonl`: every judgement.
- `results/scores.json`: the table above.
- `results/models/`: the Tribrach arm's Lean model for each example.

## Reproducing

```sh
git clone https://github.com/imandra-ai/code-logic-bench $BENCH   # keep it where sessions won't look
pip install pyyaml pydantic polars matplotlib seaborn
for arm in plain tools tribrach; do
  CLB_TRIBRACH=/path/to/built/tribrach python3 run.py answer --arm $arm --bench $BENCH
  python3 run.py judge --arm $arm --bench $BENCH
done
python3 run.py judge --arm anthropic/claude-sonnet-4.5 --bench $BENCH   # judge calibration
python3 run.py score --bench $BENCH
```
