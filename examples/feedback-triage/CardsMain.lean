import Todo.Cards

/-- Usage:
- `lake exe cards` prints the rule cards.
- `lake exe cards --write RULES.md` writes them.
- `lake exe cards --check RULES.md` fails if the file is out of date.
- `lake exe cards --json` prints them as JSON.

Every mode fails if the model breaks a rule or a rule is vacuous. -/
def main (args : List String) : IO UInt32 :=
  Todo.Cards.setup.main args
