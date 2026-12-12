import Account
import Tribrach.Evidence

/-!
# The account's verification report

`lake exe report` prints it, `--write REPORT.md` writes it and `--json`
prints `tribrach.evidence.v1`. The proofs say which way of running they are
about: one at a time, or interleaved at the awaits.
-/

open Tribrach Tribrach.Evidence

namespace Account

def report : Report where
  title := "Verification report: an account actor"
  sections := [
    { name := "One at a time"
      claims := [Claim.ofProof "Account.model" "One at a time, no operation makes the balance negative. This says nothing about overlapping calls." "Account.preserves" preserves] },
    { name := "Rules", claims := ofCards setup },
    { name := "Running at the same time", claims := ofRaces setup concurrency },
    { name := "Any number of calls"
      claims := [
        Claim.ofProof "Account.approveThenCheck" "Approve, then check: however any number of calls interleave at their awaits, the balance is never negative." "Account.approveThenCheck_never_negative" @approveThenCheck_never_negative,
        Claim.ofProof "Account.checkTwice" "Check twice: however any number of calls interleave at their awaits, the balance is never negative." "Account.checkTwice_never_negative" @checkTwice_never_negative] }]

end Account

def main (args : List String) : IO UInt32 := Account.report.main args
