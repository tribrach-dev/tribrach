import Account
import Tribrach.TriageRaces

/-!
# Triage for the account

`lake exe triage reports.json` sorts reports against every design the
model has, the one that races included: a report of two withdrawals ending
at -100 reproduces on "Check, then approve", with the fix.

`lake exe triage --shipped shipped.json` uses only the design the code
claims to ship, "Approve, then check", which the proofs say never goes
negative. The same -100 report is then "race not modelled": the code pauses
somewhere the model doesn't, so the model needs another step, or the code
isn't the design the model describes. Overlapping calls that ended where
another order ends are not a bug.
-/

open Lean Tribrach

namespace Account

def broken (b : Int) : List String :=
  if 0 ≤ b then [] else ["the balance is never negative"]

theorem broken_sound (b : Int) (h : broken b = []) : model.Inv b := by
  unfold broken at h
  show 0 ≤ b
  by_cases hb : 0 ≤ b
  · exact hb
  · simp [hb] at h

def subject : Triage.Subject model where
  version := "account-actor.v1"
  initial := 0
  equal := (· == ·)
  broken := broken
  sound := broken_sound
  decodeState := fun j => j.getObjValAs? Int "balance"
  encodeState := fun b => Json.mkObj [("balance", toJson b)]
  decodeOp := fun j =>
    match j.getObjValAs? String "op", j.getObjValAs? Nat "amount" with
    | .ok "withdraw", .ok n => .ok (.withdraw n)
    | .ok "deposit", .ok n => .ok (.deposit n)
    | .ok "withdraw", .error e | .ok "deposit", .error e => .malformed e
    | .ok other, _ => .unknown other
    | .error e, _ => .malformed e

/-- Only the design the code ships. -/
def shipped : Cards.Concurrency model := { concurrency with variants := [approveThenCheck] }

end Account

def main (args : List String) : IO UInt32 :=
  if args.contains "--shipped" then
    Triage.main Account.subject (args.filter (· != "--shipped"))
      (TriageRaces.second Account.subject Account.setup Account.shipped)
  else
    Triage.main Account.subject args
      (TriageRaces.second Account.subject Account.setup Account.concurrency)
