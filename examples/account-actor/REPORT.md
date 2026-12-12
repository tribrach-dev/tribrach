# Verification report: an account actor

Overall: **refuted** (the weakest claim decides). 3 proved, 5 checked, 1 refuted.

## One at a time

| Evidence | Claim | Source |
| --- | --- | --- |
| PROVED | One at a time, no operation makes the balance negative. This says nothing about overlapping calls. | theorem `Account.preserves` |

## Rules

| Evidence | Claim | Source |
| --- | --- | --- |
| CHECKED | A withdrawal the balance covers takes exactly that amount. | rule cards (7 situations, up to 2 actions) |
| CHECKED | A withdrawal the balance doesn't cover changes nothing. | rule cards (7 situations, up to 2 actions) |
| CHECKED | A deposit adds exactly that amount. | rule cards (7 situations, up to 2 actions) |

## Running at the same time

| Evidence | Claim | Source |
| --- | --- | --- |
| REFUTED | Check, then approve: no race between concurrent operations | interleaving search (7 start states, 2 operations at once) |
| CHECKED | Approve, then check: no race between concurrent operations | interleaving search (7 start states, 2 operations at once, 591 situations) |
| CHECKED | Check twice: no race between concurrent operations | interleaving search (7 start states, 2 operations at once, 552 situations) |

**Check, then approve: no race between concurrent operations**: counterexample

1. start from balance 100
1. first `withdraw 100`: checks the balance covers 100, then awaits approval if it does
1. second `withdraw 100`: checks the balance covers 100, then awaits approval if it does
1. first `withdraw 100`: withdraws 100
1. second `withdraw 100`: withdraws 100
1. ends in balance -100: breaks "the balance is never negative"

Fix: Check the balance after the await, in the same step as the withdrawal.

## Any number of calls

| Evidence | Claim | Source |
| --- | --- | --- |
| PROVED | Approve, then check: however any number of calls interleave at their awaits, the balance is never negative. | theorem `Account.approveThenCheck_never_negative` |
| PROVED | Check twice: however any number of calls interleave at their awaits, the balance is never negative. | theorem `Account.checkTwice_never_negative` |

Levels, weakest to strongest: refuted, unknown, assumed, observed, tested, checked (every case within a stated scope), proved (a Lean theorem).
