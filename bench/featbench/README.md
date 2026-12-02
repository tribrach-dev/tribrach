# FeatBench: does writing a Tribrach spec first help?

[FeatBench](https://github.com/TsinghuaISE/FeatBench) (MIT) gives an agent a
feature request in plain language and grades its patch with hidden tests.
FAIL_TO_PASS tests check the new behaviour; PASS_TO_PASS tests check nothing
broke. This folder compares two arms with the same model:

- **plain**: implement the request.
- **spec**: before any code, write the requested behaviour as Tribrach rules in
  `spec/` (a SpecKit project: `encode`, rules, cases, `./why table`). Settle
  every combination, including the cases the request leaves open. Then
  implement to match the table and turn its cases into tests.

## Pieces

- `env.py`: builds one Docker image per repository (`fb-<repo>`) and validates
  tasks. Each task's F2P tests must fail with only the test patch, and pass
  with the reference patch, while its P2P tests keep passing.
  - Installs are pinned to the base commit's date (`uv pip install
    --exclude-newer`), since current pytest plugins break older repositories.
  - Tests run without network.
- `run.py`: runs one headless Claude Code session per task and arm, then grades
  the patch it leaves in a fresh container.
  - Each session works in a new folder holding the repository at the base
    commit, as a one-commit history, so the fix cannot be read from later
    history.
  - `envtest` runs pytest in the task's container.
  - `summarize` writes `results/RESULTS.md`.
- `speckit/`: the spec arm's starter project. `README.md` there is the guide
  the agent reads. `./why` refuses a model that negates a derived predicate,
  because `neg` only sees given facts and such a rule would silently never block.
- `tasks.json`: the 28 tasks that validate here, from FeatBench v1.0 (156 tasks):
  - Only repositories whose environment builds were considered (40 candidates).
  - Dropped:
    - faststream, which needs a live Redis
    - the MCP SDK, whose build was refused
    - one smolagents task that needs MLX
    - 9 tasks whose reference patch does not pass its own tests here

## Pilot (Dec 2026)

Sonnet 5.5, effort high, 1 run per task and arm. Plan usage, not an API key.

| Arm | Resolved | F2P all pass | P2P broken | Median tokens read | Median output tokens | Median wall time |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| plain | 20/28 | 21 | 1 | 262k | 3.0k | 62 s |
| spec | 20/28 | 21 | 1 | 528k | 8.6k | 115 s |

- **No difference in the score.**
  - 18 tasks pass in both arms and 6 fail in both.
  - The two tasks that differ are about the API shape the hidden tests expect,
    not behaviour. aiogram-1670 (spec failed) is graded by tests that call a
    private method `_process_with_semaphore` and patch `asyncio.Semaphore`.
    conan-18578 (plain failed) is graded by the exact order of make arguments.
- **Spec-first costs about 2× the tokens and time.** Every spec session wrote
  a spec (28/28), with a median of 2 `./why` calls.
- This matches what the long-session study in `../why-queries` found. FeatBench
  tasks are single, small features (the median reference patch changes 14
  lines), and there are few interacting conditions to settle. The specs pay
  off when a change has to agree with rules that already exist; a one-shot
  feature request does not have those.
- 6 tasks fail in both arms, and both arms fail them the same way. The hidden
  tests expect names or structure that the request does not state.

Caveats:
- One run per arm.
- 28 tasks.
- Hidden tests often check structure that no spec could settle.

## Reproducing

```sh
# Docker running; FeatBench's dataset/featbench_v1_0.json filtered to candidates.json in $FB_WORK
export FB_WORK=/path/to/work FB_TRIBRACH=/path/to/tribrach   # a built copy of this repository
python3 env.py build <owner/repo>          # once per repository
python3 env.py validate <instance_id>...   # writes the JSON line per task
python3 run.py run --model claude-sonnet-5-5 --arms plain,spec --reps 1
python3 run.py summarize
```

`results/runs-<model>.jsonl` holds one line per run: resolved, F2P/P2P counts,
tokens, tool and `./why` calls, wall time and list-price cost.
