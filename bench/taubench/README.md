# tau-bench airline: a Tribrach policy guard

[tau2-bench](https://github.com/sierra-research/tau2-bench) (MIT) has an agent
serve simulated customers under a written policy, using tools over a database.
A task passes when the final database matches the reference, and the agent
said the required facts. This folder asks one question: **does enforcing the
airline policy as Tribrach rules raise the pass rate?**

## Pieces

- `policy/`: the airline policy as rules (Lean, Tribrach.Logic). `Policy.lean`
  encodes one proposed write (a cancellation, a flight, cabin, bag or passenger
  change, a booking or a certificate) plus the database state it touches as
  facts. The rules then decide `refuse_*` or `cancel_ok`.
  - `policy table` checks the 25 cases in `cases.json`.
  - `policy decide < situation.json` prints the verdict with its why tree.
- `guard.py`: with `TAU_CHECK=1` it instead gives the agent a read-only
  `check_policy(action, arguments)` tool that asks the same rules about a write
  the agent is considering and answers with the verdict and why; nothing is
  enforced. With `TAU_GUARD=1`, it wraps the environment's tool calls. Before
  a write runs, it builds the situation from the database and asks `policy
  decide`. A refused call does not run. The agent gets the refusal and the rule
  behind it as the tool error. The policy text the agent reads is unchanged.
- `tau.py`: runs the tau2 CLI with the guard installed.
- `run_arm.sh`: one arm over a list of task ids.
- `bridge.py`: an OpenAI-compatible endpoint that answers each request with one
  `claude -p` call, so runs use a Claude plan rather than an API key. LiteLLM
  sees it as the model `openai/bridge`.

### What the guard enforces

| Rule | Enforced |
| --- | --- |
| Basic economy flights cannot change. A cabin change that keeps the flights is allowed. | yes |
| No cabin change once a segment has flown | yes |
| Origin, destination and trip type stay the same | yes |
| Flight and bag changes are paid by one gift card or credit card in the profile | yes |
| At most 1 certificate, 1 credit card and 3 gift cards, all from the profile | yes |
| Bags can be added, not removed. Non-free bags follow the allowance table. | yes |
| The passenger count cannot change. At most 5 passengers. | yes |
| Cancellation needs one of: booked within 24 h, an airline-cancelled flight, business cabin, or insurance | yes. For insurance, the reason given (health or weather) is not in the API, so it is not checked. |
| A flown reservation cannot be cancelled by the agent | yes |
| Certificates only for $100 or $50 × passengers, and only for eligible users | yes |
| Confirm with the user first; no unrequested compensation; transfer rules | no (conversational) |

The guard was checked against the reference: replaying every task's reference
actions in order, it allows all 49 reference writes. The guard also sees the
evaluator's own replays, which is harmless because those are reference writes.

## Pilot (Dec 2026)

Sonnet 5.5 (effort high) plays both the agent and the simulated user, through
the bridge. Settings: 50 airline tasks, 1 trial per arm, and
`--communicate-scorer substring` (the original tau-bench check; the default
semantic judge calls an OpenAI model).

| Arm | Passed | Median messages |
| --- | --- | --- |
| plain | 43/50 | 22 |
| guard | 44/50 | 23 |
| check (advisory tool) | 39/50 | 22 |

**The check arm is a noise measurement, not a result.** The agent never
called `check_policy`, in any of the 50 tasks. So that arm is plain with one
unused tool in the list. Even so, 8 tasks came out differently from plain
(2 better, 6 worse). One trial per arm therefore moves by about ±4 tasks, and
none of the differences in this table mean anything. Any claim needs several
trials per task (tau2's pass^k).

- **No real difference.** Only one task differs: task 44 passed with the guard
  and failed plain. There, plain simply missed one of three upgrades, which has
  nothing to do with the guard.
- The guard refused calls in 2 tasks, and both tasks failed in both arms.
  - Task 29: the agent tried to move a DTW–LGA trip to JFK. The guard rightly
    refused (destination change), but the agent then booked a new trip without
    cancelling the old one. The reference is cancel then book.
  - Task 31: the agent tried to change a basic economy reservation's flights.
    The guard refused, and the agent upgraded the cabin and then changed the
    flights. The policy allows that (reference task 32 does the same). The task
    fails because the customer only wanted a change under $100.
- **Most remaining failures are the agent doing too little**: tasks 16, 32, 39
  and 44 refuse or skip a change that the policy allows. Task 7 fails only on
  the stated facts. A guard that blocks writes cannot fix doing too little.

Caveats:
- One trial per arm.
- Sonnet also simulates the user, unlike the published tau2 runs.
- I wrote the rules from the policy text. Where the text is open (upgrade then
  change), the reference tasks decided it.

Next:
- An advisory tool goes unused unless the agent is told about it. The next
  advisory arm would add one line to the policy ("before you refuse or skip a
  requested change, ask `check_policy`").
- Run several trials per arm, so that differences can be told from noise.

## Reproducing

```sh
git clone https://github.com/sierra-research/tau2-bench  # into $TAU_WORK, with a venv there
cd policy && lake build && ./.lake/build/bin/policy table && cd ..
python3 bridge.py --port 8765 &                            # needs `claude` signed in
TAU_WORK=... ./run_arm.sh plain pilot-plain 1 $(seq 0 49)
TAU_WORK=... ./run_arm.sh guard pilot-guard 1 $(seq 0 49)
TAU_WORK=... ./run_arm.sh check pilot-check 1 $(seq 0 49)
```

`results/pilot-airline-sonnet.jsonl` holds each run's reward, the reward
breakdown, the write calls, `check_policy` calls and guard refusals.
