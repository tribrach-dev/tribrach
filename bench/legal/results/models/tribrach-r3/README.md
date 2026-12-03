# This model: federal income tax and unemployment excise tax

`Law.lean` models the statutes in `../statute.md`: §1, §2, §63, §68, §151, §152, §7703 (income tax) and
§3301, §3306 (employer excise tax). Write a case as JSON (format and conventions in **INPUT.md**), then

```
./why case.json            # decisions with why trees, then the amount with a trace; last line = the tax
./why case.json facts
./why case.json whynot head_of_household Alice
./check-tests.sh           # the four training cases in examples/ and the hand-computed cases in tests/
```

Status questions are rules named after their subsections (`"§2(a)(1), (2): surviving spouse …"`,
`"§2(b)(1)(A)(i) …"`, `"§152(c)(1): qualifying child …"`, `"§3306(c)(21) …"`). The arithmetic is in `amount`,
one trace line per step. Because `neg` only sees given facts, the rules run in six stages (`stages` in
`Law.lean`): after a stage, `encode` adds what it did not decide (`not_surviving_spouse`, `not_married`,
`non_qualifying_child`, …) as given facts for the next stage. `INPUT.md` lists the readings the statutes leave open.

The framework notes below are the generic Tribrach project notes.

# Writing a statute as a Tribrach model

This folder is a small Lean 4 project. You write the statute once as a
model, and `./why <case.json>` decides a case. The output names every
provision that applied, with a why tree, and a step-by-step trace of the
amount.

## Files

- `Law.lean`: the model.
- `example.json`, `examples/`, `tests/`: cases (JSON in the shape `encode` reads, see INPUT.md).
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
