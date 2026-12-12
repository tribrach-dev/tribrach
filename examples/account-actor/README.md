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

```sh
lake build
lake exe cards                     # print the page
lake exe cards --write RULES.md    # regenerate RULES.md
lake exe report --write REPORT.md  # regenerate REPORT.md
```

`check.sh` fails if [RULES.md](RULES.md) or [REPORT.md](REPORT.md) is out
of date, or if a variant's result changes.
