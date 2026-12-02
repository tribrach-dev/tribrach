import Booking
import Tribrach.Evidence

/-!
# The booking change's verification report

`lake exe report` prints it, `--write REPORT.md` writes it and `--json`
prints `tribrach.evidence.v1`. Each claim says what it rests on: a theorem,
the rule cards search, or the interleaving search.
-/

open Tribrach Tribrach.Evidence

namespace Booking

/-- One at a time, every operation keeps "every ticket has a seat" and "at
most two seats". -/
theorem preserves : model.Preserves := by
  intro o ⟨t, s⟩ ⟨h, hle⟩
  cases o
  · by_cases ht : t < 2
    · have e : model.step .book (t, s) = (t + 1, s + 1) := by simp [ht]
      rw [e]; exact ⟨by omega, by omega⟩
    · have e : model.step .book (t, s) = (t, s) := by simp [ht]
      rw [e]; exact ⟨h, hle⟩
  · exact ⟨by simp [h], by omega⟩

def report : Report where
  title := "Verification report: two-seat booking"
  sections := [
    { name := "Model"
      claims := [Claim.ofProof "Booking.model" "One at a time, every operation keeps every ticket matched to a seat and at most two seats taken." "Booking.preserves" preserves] },
    { name := "Rules", claims := ofCards setup },
    { name := "Running at the same time", claims := ofRaces setup concurrency }]

end Booking

def main (args : List String) : IO UInt32 := Booking.report.main args
