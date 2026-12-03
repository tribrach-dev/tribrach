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

## Results (Dec 2026)

Each arm was translated three times, independently. Each translation decided
all 96 cases, then went through one maintenance round, and decided them again.

### Three translations per arm, before and after one fix round

Exact answers out of 96 (within 10% in brackets):

| Arm | Translation 1 | Translation 2 | Translation 3 | Mean |
| --- | ---: | ---: | ---: | ---: |
| plain (no translation) | | | | 68 (83) |
| Tribrach, as translated | 73 (93) | 88 (95) | 77 (93) | 79.3 |
| Tribrach, after the fix round | 89 (95) | 88 (95) | 90 (95) | **89.0** |
| Python, as translated | 90 (96) | 89 (96) | 85 (94) | 88.0 |
| Python, after the fix round | 89 (96) | 89 (96) | 85 (94) | 87.7 |

Costs (list price of the plan usage; all runs are Sonnet 5.5 at effort high):

| Arm | Translation (each) | Fix round (each) | 96 cases | Median tokens read per case |
| --- | --- | --- | ---: | ---: |
| plain | none | none | $5.84 | 22k |
| Tribrach | 26 to 38 min, 6 to 11M tokens read, $3.70 to $4.95 | 7 to 9 min, $1.16 to $1.55 | $10.34 to $11.93 | 116k to 166k |
| Python | 8 to 9 min, 0.6 to 0.9M tokens read, $1.11 to $1.34 | 4 to 5 min, $0.73 to $0.91 | $7.93 to $8.91 | 110k to 119k |

### What the replicates show

- **Writing the statute down once beats reading it for every case**, in all
  12 runs: 73 to 90 exact against 68 plain, and 93 to 96 within 10% against
  83 plain.
- **Before the fix round, the Tribrach translations were worse and less
  steady** (73, 88, 77 against 90, 89, 85). Two of the three Tribrach
  translations read "the taxpayer" in §151(b) as one person on a joint
  return, and so allowed one personal exemption where the answers give two.
  None of the Python translations did. That one reading accounts for 18 of
  the 23 misses of translation 1 and most of the 19 misses of translation 3
  (+$300, +$560, +$620 or +$1,120: one exemption at the marginal rate).
  With three translations per arm, 2 of 3 against 0 of 3 is a hint, not a
  measured rate.
- **The fix round removed it.** The case sessions could not change the model,
  but they flagged the doubtful reading in their notes. The maintenance
  session saw only those notes and the statute, never the answers. In both
  Tribrach translations that had the misreading, it changed §151(b) to "each
  spouse is a taxpayer", citing the notes and the statute, and the score rose
  from 73 to 89 and from 77 to 90. The third Tribrach translation and the
  Python translations had no such mistake, and their fix rounds changed little
  (one Python case got worse).
- **After one fix round the arms are level**: 89.0 against 87.7 exact, and
  95 against 94 to 96 within 10%. The difference is within the spread
  between translations of one arm.
- **A shared floor.** Seven cases (10, 29, 47, 51, 63, 64, 78) are missed by
  most runs of both arms with the same wrong amount, for example +$148 on
  case 29 in 11 of 12 runs. These are readings that both arms take the same
  way, against the dataset's answer. The answers were not checked here, so
  this does not say which side is right. It caps both arms near 89.
- **Tribrach costs more.** Its translation reads 7 to 17 times as many tokens
  and costs about 3 times as much, and each case reads more because the why
  trees are long.
- **Unknown facts.** Both models ask for facts that many cases do not give,
  such as dates of birth. The case sessions filled in assumptions and said so,
  in 36 to 68 of the 96 notes per run. That mostly did not change the answer.

So on this benchmark the Tribrach rules model did not decide cases better than
a plain Python calculator. Where it made a reading mistake, the mistake was
systematic and the case sessions reported it, and one round of maintenance
from those reports fixed it. The Python translations simply did not make that
mistake in these three tries.

The entailment half of SARA (272 single-subsection true/false cases) is at
258/272 plain (95%), which leaves little room, so it was not run further.

## Files

- `plain.py`: the plain arm (`numeric` or `entailment`).
- `once.py`: `translate`, then `cases`, then `maintain` and `cases --fixed`,
  for either arm. `--rep K` selects the K-th translation.
- `lawkit/`: the starting Tribrach project for a statute (`Law.lean` with a toy
  example, `./why`, and the guide in `README.md`).
- `results/`:
  - `plain-*.jsonl` and `once-*.jsonl`: one line per case (prediction, answer,
    tokens, wall time, cost, `model_gap`).
    Names: arm, `-rK` for translations 2 and 3, `-m1` after the fix round.
  - `models/`: every translated model as it was used, with each session's
    own `INPUT.md` and training examples. The `-m1` folders also hold the
    notes the fix round read (`notes.json`), its `CHANGES.md`, and its usage
    (`maintain.json`).

## Reproducing

```sh
# LegalBench data: data/sara_numeric/{train,test}.tsv under $DATA (from huggingface.co/datasets/nguha/legalbench)
python3 plain.py numeric --data $DATA --out results/plain-numeric-claude-sonnet-5-5.jsonl
LEGAL_TRIBRACH=/path/to/built/tribrach python3 once.py translate --arm tribrach --data $DATA --work $WORK
python3 once.py translate --arm python --data $DATA --work $WORK
python3 once.py cases --arm tribrach --data $DATA --work $WORK
python3 once.py cases --arm python --data $DATA --work $WORK
python3 once.py maintain --arm tribrach --data $DATA --work $WORK
python3 once.py cases --arm tribrach --fixed --data $DATA --work $WORK
# add --rep 2, --rep 3 for further translations
```
