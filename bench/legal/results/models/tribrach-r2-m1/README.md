# This model: U.S. federal income tax and employer excise tax

`Law.lean` models the statutes in `../statute.md` (§§1, 2, 63, 68, 151, 152, 7703 and §§3301, 3306).
**Write cases as described in `INPUT.md`**; `example.json` is the surviving-spouse training case.
`examples/` holds the four training cases (all reproduced) and `tests/` further cases with
hand-worked answers; `./check.sh` runs them all. Decisions are rules named after subsections
(`§2(a)(1)`, `§152(c)(1)`, ...); the arithmetic is in `amount`, with one trace line per step.

---

# Writing a statute as a Tribrach model

This folder is a small Lean 4 project. You write the statute once as a
model, and `./why <case.json>` decides a case. The output names every
provision that applied, with a why tree, and a step-by-step trace of the
amount.

## Files

- `Law.lean`: your model. It holds a toy example; replace it.
- `example.json`: a case for the toy model. Cases are JSON in the shape you
  choose in `encode`.
- `./why <case.json>`: the decisions with their why trees, then the amount
  with its trace.
- `./why <case.json> facts`: the facts `encode` produced.
- `./why <case.json> whynot <pred> [args...]`: why a decision does not follow.

`./why` rebuilds the model first (the first build takes about 20 s).

## The model

```lean
def encode (j : Json) : Except String (List Fact) := ...   -- case JSON -> given facts
def rules : List Rule := [...]                             -- status questions, as Datalog
def templates : Templates := [("pred", "sentence with $1, $2")]
def amount (j : Json) (decided : List Fact) : Except String (Int × List String) := ...
def model : SpecModel := { encode, rules, templates, decisions := ["pred", ...] }
```

- **Rules decide statuses**: who is married, who is a dependent, which
  filing status or section applies. Name each rule after its subsection
  (`"§2(b)(1)(A) ..."`), so the why tree cites the statute.
  - Facts are a predicate and string arguments: `fact "married" ["Alice", "Bob"]`.
  - `when cond (fact ...)` gives a fact only if `cond` holds.
  - A rule looks like `{ name, head := atom "p" [v "X"], body := [atom "q" [v "X"], atom "r" [c "fixed"]], neg := [...] }`.
  - `v "X"` is a variable and `c "x"` a constant.
  - Several rules with the same head mean "or".
- **`neg` only sees facts that `encode` gives.** It cannot negate a
  predicate that a rule derives, and `./why` refuses such a model. Compute
  "otherwise" conditions (dates, ages, thresholds) in `encode`, or write out
  the positive cases.
- **`amount` does the arithmetic** from the case and the decided facts.
  Return the trace lines that show each step and the subsection it comes
  from. Lean `Int` division rounds down; round where the statute says to.

JSON helpers from SpecKit: `getInt`, `getStr`, `getBool` and `getArr`
(error if missing); `optStr`, `optInt` and `optBool` (an `Option`); `has`;
`isNull`; `strs`.
