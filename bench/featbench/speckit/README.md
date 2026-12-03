# Writing a behaviour spec with Tribrach

This folder is a small Lean 4 project. You describe the behaviour a change
must have as **rules**, list **cases**, and `./why` tells you what the rules
decide for each case and why. Use it to settle every combination of
conditions before you write code; the table becomes your test plan.

## Files

- `Spec.lean`: your model. It holds an example (ticket refunds); replace it.
- `cases.json`: situations to decide, `[{"id": ..., "note": ..., "input": {...}}]`.
  `input` is whatever JSON shape you choose; `note` is optional.
- `./why table`: every case and the decisions the rules make.
- `./why <case-id>`: one case's decisions, each with its why tree.
- `./why <case-id> whynot <pred> [args...]`: why a decision does not follow.
- `./why <case-id> facts`: the facts `encode` produced.

`./why` rebuilds the spec first (a few seconds; the first build takes about
20 s). Build errors are printed instead of answers.

## The model

```lean
import SpecKit
open Tribrach.Logic SpecKit
open Lean (Json)

def encode (j : Json) : Except String (List Fact) := ...  -- JSON -> given facts
def rules : List Rule := [...]                            -- Datalog rules
def templates : Templates := [("pred", "sentence with $1, $2")]
def model : SpecModel := { encode, rules, templates, decisions := ["pred", ...] }
```

- **Facts** are a predicate and string arguments: `fact "issuer" ["acme"]`.
  `when cond (fact ...)` gives the fact only if `cond` holds. Do numeric
  comparisons and string tests in `encode`, and give the result as a fact.
- **Rules**: `{ name := "...", head := atom "p" [v "X"], body := [atom "q" [v "X"], atom "r" [c "fixed"]], neg := [atom "s" [v "X"]] }`.
  `v "X"` is a variable, `c "x"` a constant. The head holds when every
  body atom matches and no `neg` atom does. Several rules with the same head
  mean "or".
- **`neg` only sees facts that `encode` gives.** It cannot negate a
  predicate that a rule derives; `./why` refuses such a model. For
  "otherwise" cases, compute the condition in `encode` or write the
  positive cases out.
- **Decisions** are the predicates listed in `decisions`; `./why table`
  prints those facts per case, such as `accept`, `raise ValueError`,
  `output partitioned`.

JSON helpers from SpecKit: `getInt/getStr/getBool/getArr j "key"` (error if
missing), `optStr/optInt/optBool j "key"` (an `Option`), `has j "key"`,
`isNull j "key"` (missing or null), `strs j "key"` (a list of strings).

## Working with it

1. Read the request and the code, and choose the inputs and decisions that
   describe the behaviour (one situation per case).
2. Write the rules. Put every condition the request states into a rule.
3. Add cases for each rule and for the combinations between them: defaults,
   missing or empty values, two conditions at once, and anything the request
   does not say outright. Give an open case a `note` and decide it.
4. `./why table`; read the trees of any surprising case; fix rules or cases.
5. Write the code to match the table, and tests from its cases.
