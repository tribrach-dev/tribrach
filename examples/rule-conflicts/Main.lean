import Refunds
import Policy

/-- `lake exe conflicts written|fixed [--write PATH | --check PATH] [--expect-conflict]`,
`lake exe conflicts vectors` to print the agreed decision's replay vectors, or
`lake exe conflicts spec written|fixed|unticketed|window SPEC.md …` for the
spec check and its ticket gate (`--base`, `--conflicts`, `--require-ticket`). -/
def main : List String → IO UInt32
  | "spec" :: "written" :: rest => Refunds.asWritten.specMain rest
  | "spec" :: "fixed" :: rest => Refunds.fixed.specMain rest
  | "spec" :: "unticketed" :: rest => Refunds.unticketed.specMain rest
  | "spec" :: "window" :: rest => Refunds.window.specMain rest
  | "written" :: rest => Refunds.asWritten.conflictMain "Rule conflicts: refunds as written" rest
  | "fixed" :: rest => Refunds.fixed.conflictMain "Rule conflicts: refunds, fixed" rest
  | ["vectors"] => do IO.print Refunds.vectorsText; return 0
  | _ => do IO.eprintln "usage: conflicts written|fixed [--write PATH | --check PATH] [--expect-conflict] | vectors | spec written|fixed|unticketed|window SPEC.md …"; return 2
