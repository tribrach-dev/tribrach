# Statutes once, cases many: SARA tax cases

SARA (Statutory Reasoning Assessment, Holzenberger et al. 2020; here from
[LegalBench](https://huggingface.co/datasets/nguha/legalbench), CC-BY-4.0)
asks how much tax a person owes. It has 96 test cases, and every one uses the
same statute: excerpts of the US tax code (§1, 2, 63, 68, 151, 152, 3301, 3306
and 7703, about 29k characters). So the statute can be written down once and
then applied to every case.

Arms, all Sonnet 5.5 at effort high, run on a Claude plan through `claude -p`:

- **plain** (`plain.py`): one call per case, with the statute and the case in
  the prompt and no tools.
- **Tribrach once** (`once.py --arm tribrach`):
  - One session turns the statute into a Tribrach model, starting from
    `lawkit/`. Statuses are Datalog rules named after their subsections, with
    why trees. The arithmetic is in Lean, with a trace.
  - The session sees only the statute and LegalBench's 4 training cases with
    their answers.
  - Then one fresh session per case writes the case as JSON, runs
    `./why case.json`, checks the output against the case, and answers. The
    model is read-only in these sessions; anything it cannot represent goes in
    `model_gap`.
- **Python once** (`once.py --arm python`): the same, but the statute becomes
  a Python calculator with a trace. This is the control: does Tribrach add
  anything over writing the statute as plain code?

## Results (Dec 2026, one translation per arm)

| Arm | Exact | Within 10% | Median tokens read per case | List-price cost of the 96 cases | One-time translation |
| --- | ---: | ---: | ---: | ---: | --- |
| plain | 68/96 | 83/96 | 22k | $5.84 | none |
| Tribrach once | 73/96 | 93/96 | 156k | $11.32 | 26 min, 8.5M tokens read, $3.99 |
| Python once | **90/96** | **96/96** | 110k | $7.96 | 9 min, 0.9M tokens read, $1.33 |

Writing the statute down once beat reading it for every case, in both arms.
The large errors disappear: plain is off by up to $356k on some cases, while
both "once" arms are within 10% on 93 to 96 cases.

The Tribrach arm lost to the Python arm because of one translation mistake,
not because of how the cases were decided.
- Its model reads "the taxpayer" in §151(b) as one person, even on a joint
  return. So it allows one personal exemption where the answers give two.
- 18 of its 23 misses are exactly that one exemption times the marginal
  rate: +$300 (15%), +$560 (28%), +$620 (31%), +$1,120.
- The Python model read §151(b) as the answers do. Its 6 misses are all
  $500, except none, and come from per-case readings.
- Plain makes the same exemption mistake on several cases (+300, +560, +620),
  so it is an easy misreading of this statute.
- The per-case sessions noticed it. In 19 Tribrach cases, `model_gap`
  questions the spouse's exemption on a joint return. But the model was
  read-only, so they answered with it.

What this does and does not show:
- With one translation per arm, the Tribrach-against-Python gap is the
  difference between two translations, not between two methods. Each
  translation is a single sample.
- A rules model turns scattered per-case mistakes into one systematic mistake.
  One fix would correct about 17 cases, and the cases themselves flag it. That
  is useful for maintenance, but this run did not include a maintenance step.
- The Tribrach translation cost about 3× as much as the Python one, and its
  per-case sessions read about 40% more (why trees are long).
- Placeholder birth dates: both models ask for dates of birth that many cases
  do not give, and the case sessions filled in assumptions (47 Tribrach and
  59 Python notes). That mostly did not change the answer.

The entailment half of SARA (272 single-subsection true/false cases) is at
258/272 plain (95%), which leaves little room, so it was not run further.

## Files

- `plain.py`: the plain arm (`numeric` or `entailment`).
- `once.py`: `translate`, then `cases`, for either arm.
- `lawkit/`: the starting Tribrach project for a statute (`Law.lean` with a toy
  example, `./why`, and the guide in `README.md`).
- `results/`:
  - `plain-*.jsonl` and `once-*.jsonl`: one line per case (prediction, answer,
    tokens, wall time, cost, `model_gap`).
  - `models/`: the two translated models as they were used, with each
    session's own `INPUT.md` and training examples.

## Reproducing

```sh
# LegalBench data: data/sara_numeric/{train,test}.tsv under $DATA (from huggingface.co/datasets/nguha/legalbench)
python3 plain.py numeric --data $DATA --out results/plain-numeric-claude-sonnet-5-5.jsonl
LEGAL_TRIBRACH=/path/to/built/tribrach python3 once.py translate --arm tribrach --data $DATA --work $WORK
python3 once.py translate --arm python --data $DATA --work $WORK
python3 once.py cases --arm tribrach --data $DATA --work $WORK
python3 once.py cases --arm python --data $DATA --work $WORK
```
