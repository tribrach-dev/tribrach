# Rule cards for a two-seat booking

The smallest use of `Tribrach.Cards`. `Seats.lean` holds only what the
project owns: a two-seat model, three rules, three seeded bugs and one
question. The library searches every state reachable from "no seats taken",
builds a card per rule with allowed and forbidden examples, reports findings
and answers the question with a tabled search.

```sh
lake build
lake exe cards                    # print the page
lake exe cards --write RULES.md   # regenerate RULES.md
lake exe cards --json             # the same, as tribrach.cards.v1 JSON
```

`check.sh` fails if [RULES.md](RULES.md) is out of date. For a larger
example with fixtures for every finding, see
[feedback-triage](../feedback-triage).
