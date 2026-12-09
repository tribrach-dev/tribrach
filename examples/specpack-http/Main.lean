import RetryClient

open Tribrach RetryClient

/-- `lake exe retry cards [--write PATH | --check PATH | --spec SPEC.md …]`: the
client's rule cards, every rule inherited from specpack-http;
`lake exe retry pack client|undeclared|widened|widened-ticketed|too-many`: the
inherited rules and their overrides, exit 1 on any finding (`TR11xx`). -/
def main : List String → IO UInt32
  | "cards" :: rest => client.main rest
  | ["pack", which] => do
    let run {m} (uses : List (Pack.Inherited m)) (os : List Pack.Override) : IO UInt32 := do
      IO.print ("\n".intercalate (Pack.render uses os))
      Pack.report uses os
    match which with
    | "client" => run uses overrides
    | "undeclared" => run uses []
    | "widened" => run widenedUses overrides
    | "widened-ticketed" => run widenedUses widenedOverrides
    | "too-many" => run tooMany overrides
    | _ => do IO.eprintln s!"unknown case {which}"; return 2
  | _ => do
    IO.eprintln "usage: retry cards [ARGS] | retry pack client|undeclared|widened|widened-ticketed|too-many"
    return 2
