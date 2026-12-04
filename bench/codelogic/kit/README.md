# Answering questions about a function with Tribrach

This folder is a small Lean 4 project. You write the function you are asked
about as a Tribrach model, and the tools answer from the model instead of
from a reading of the code. The example in `Logic.lean` is a fictional vent
controller; replace it.

## Files

- `Logic.lean`: the model.
  - `Input`, with `ofJson`/`toJson`.
  - `facts`: every condition the code tests, as a given fact.
  - `rules`: one rule per branch that decides something, named after the
    line, so a why tree says which branch decided.
  - `direct`: the same function written directly in Lean, to check the
    rules against, and for proofs.
  - Theorems: properties proved for every input.
- `./why <input.json>`: the decisions for one input, each with its why tree.
  - `./why <input.json> facts`: the facts `encode` produced.
  - `./why <input.json> whynot <pred>`: why a decision does not follow, and
    what would make it follow.
- `Scan.lean`, run as `./.lake/build/bin/scan`: runs every input in a grid
  around the code's thresholds, and lists the distinct scenarios (same
  decisions by the same rules), with one example input each. It also checks
  that the rules and `direct` agree on the whole grid. Edit `grid`.

`./why` rebuilds first. `lake build` builds everything, including the
theorems; a theorem that does not hold fails the build.

## How to use it for the questions

- **"How many scenarios, and which thresholds?"** Put every threshold the
  code tests in the scan's grid, run it, and report the distinct scenarios
  it lists. Say what you counted as one scenario.
- **"Can X ever happen?"** Either find an input in the scan where it does
  (then show it with `./why`), or prove it can't: a theorem about `direct`
  for every input (`unfold`, `split`, `simp_all`, `omega`). A scan that
  doesn't find it is not a proof; the grid can miss a case.
- **"Can this property be violated?"** State it as a theorem. If the proof
  goes through, it holds for every input. If it fails, the goal Lean is stuck
  on usually names the counterexample; confirm it with `./why` and the
  original code.
- Check the model against the original code on a few inputs (run the
  Python), so that you answer about the code, not about a mistake in the
  model.

Rules: `neg` only sees given facts, so compute conditions in `facts` and
write "otherwise" branches as the positive cases they leave (see line 8 in
the example). No `sorry`.
