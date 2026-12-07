import Refunds
import Policy

/-- `lake exe conflicts written|fixed [--write PATH | --check PATH] [--expect-conflict]`,
or `lake exe conflicts vectors` to print the agreed decision's replay vectors. -/
def main : List String → IO UInt32
  | "written" :: rest => Refunds.asWritten.conflictMain "Rule conflicts: refunds as written" rest
  | "fixed" :: rest => Refunds.fixed.conflictMain "Rule conflicts: refunds, fixed" rest
  | ["vectors"] => do IO.print Refunds.vectorsText; return 0
  | _ => do IO.eprintln "usage: conflicts written|fixed [--write PATH | --check PATH] [--expect-conflict] | vectors"; return 2
