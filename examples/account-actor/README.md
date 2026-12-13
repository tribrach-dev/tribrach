# An actor that awaits between its check and its withdrawal

An account actor checks its balance, awaits an approval, then withdraws.
There is no data race, so a compiler that rules those out accepts it, but
other calls run during the await, and two withdrawals can both pass the
check. The code between two awaits is one step of `Tribrach.Interleave`.

- **Check, then approve** has the race: two withdrawals of 100 from a
  balance of 100 end at -100.
- **Approve, then check** awaits first, then checks and withdraws in one
  step. The search finds no race.
- **Check twice** refuses early and checks again after the await. Its steps
  differ from the design above, and it is just as safe: what matters is the
  result, not whether the steps line up.

Two kinds of proof, and only one sees the race:

- `Account.preserves` runs each operation from start to finish. It is true
  whichever design the code uses, so it can't tell them apart.
- `approveThenCheck_never_negative` and `checkTwice_never_negative` are
  about interleavings: any number of calls, any amounts, any balance. They
  follow from `Steps.Preserves` (every step keeps the invariant), which
  `checkThenApprove_not_preserves` shows is false for the design that races.

The search and the proofs cover different things. The search is bounded to
two calls, and also checks that every run ends where some one-at-a-time
order would. The proofs have no bound, and cover the invariant only.

## Triage

Reports of calls marked `overlapping` (in flight together) are replayed in
every order, then on every way of running.

- `lake exe triage reports.json` uses every design the model has. Two
  withdrawals of 100 ending at -100 reproduce on "Check, then approve", so
  the report is a code bug with the trace and the fix. Two withdrawals that
  ended where the other order ends are not a bug.
- `lake exe triage --shipped shipped.json` uses only the design the code
  claims to ship, "Approve, then check". The same -100 report is
  `race-not-modelled`: nothing in that model reaches it, so either the code
  pauses where the model doesn't, or the code isn't that design. The model
  needs a look before the code.

```sh
lake build
lake exe cards                     # print the page
lake exe cards --write RULES.md    # regenerate RULES.md
lake exe report --write REPORT.md  # regenerate REPORT.md
```

`check.sh` fails if [RULES.md](RULES.md) or [REPORT.md](REPORT.md) is out
of date, if a variant's result changes, or if a sample report's triage changes.
