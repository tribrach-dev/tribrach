# Verification report: two-seat booking

Overall: **refuted** (the weakest claim decides). 1 proved, 4 checked, 1 refuted.

## Model

| Evidence | Claim | Source |
| --- | --- | --- |
| PROVED | One at a time, every operation keeps every ticket matched to a seat and at most two seats taken. | theorem `Booking.preserves` |

## Rules

| Evidence | Claim | Source |
| --- | --- | --- |
| CHECKED | Booking takes a seat and sells a ticket while a seat is free. | rule cards (2 situations, up to 3 actions) |
| CHECKED | Booking when both seats are taken changes nothing. | rule cards (1 situations, up to 3 actions) |
| CHECKED | Cancelling gives back a seat and a ticket, if any were taken. | rule cards (3 situations, up to 3 actions) |

## Running at the same time

| Evidence | Claim | Source |
| --- | --- | --- |
| REFUTED | Read, then write: no race between concurrent operations | interleaving search (3 start states, 2 operations at once) |
| CHECKED | Conditional write: no race between concurrent operations | interleaving search (3 start states, 2 operations at once, 179 situations) |

**Read, then write: no race between concurrent operations**: counterexample

1. start from 1 taken, 1 sold
1. `book` (1): reads the seats taken
1. `cancel` (2): gives back a seat and a ticket
1. `book` (1): writes 2 taken and sells a ticket
1. ends in 2 taken, 1 sold: breaks "every ticket has a seat"

Levels, weakest to strongest: refuted, unknown, assumed, observed, tested, checked (every case within a stated scope), proved (a Lean theorem).
