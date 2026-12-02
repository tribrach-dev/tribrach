import Tribrach.Evidence

/-!
Checks on claim keys, revision claims and provenance in
`Tribrach.Evidence`. Each `#guard` runs when the file is elaborated:
`lake env lean tools/EvidenceChecks.lean`.
-/

open Tribrach Tribrach.Evidence

private def meters : Contract :=
  { id := ⟨"meters.start"⟩, leanName := "Meters.start", revision := 2, stamp := "0123456789abcdef" }

private def plain : Claim :=
  { subject := "Seats", statement := "at most two seats", level := .checked, source := "rule cards" }

-- A claim without a contract is keyed by section and subject; with one,
-- by the contract id alone, so renaming a section keeps the match.
#guard Claim.key "Rules" plain == "Rules/Seats"
#guard Claim.key "Rules" (plain.about meters) == "contract:meters.start"
#guard Claim.key "Renamed" (plain.about meters) == Claim.key "Rules" (plain.about meters)

-- A revision record becomes a claim at its compatibility level.
#guard (Claim.ofRevision meters { id := ⟨"meters.start"⟩, revision := 2, compat := .tested "exchanges" }).level == .tested
#guard (Claim.ofRevision meters { id := ⟨"meters.start"⟩, revision := 2, compat := .checked "theorem v2_serves_v1" }).level == .proved
-- A record made at another stamp is unknown, whatever it says.
#guard (Claim.ofRevision meters { id := ⟨"meters.start"⟩, revision := 2, compat := .checked "theorem v2_serves_v1", stamp := some "ffffffffffffffff" }).level == .unknown
#guard (Claim.ofRevision meters { id := ⟨"meters.start"⟩, revision := 2, compat := .checked "theorem v2_serves_v1", stamp := some "0123456789abcdef" }).level == .proved

-- Two claims about one contract can't be told apart.
private def twice : Report :=
  { title := "t", sections := [{ name := "A", claims := [plain.about meters] }, { name := "B", claims := [plain.about meters] }] }
#guard twice.duplicateKeys == ["contract:meters.start"]
#guard ({ title := "t", sections := [{ name := "A", claims := [plain] }, { name := "B", claims := [plain] }] } : Report).duplicateKeys.isEmpty

-- JSON: the new fields appear only when set, so older reports are unchanged.
#guard (plain.toJson.getObjVal? "contract").toOption.isNone
#guard ((plain.about meters).toJson.getObjValAs? Nat "revision").toOption == some 2
#guard ({ title := "t", sections := [] } : Report).toJson.getObjVal? "provenance" |>.toOption.isNone
#guard (({ title := "t", sections := [], provenance := some { commit := some "abc", tools := [("x", "1")] } } : Report).toJson.getObjVal? "provenance"
  |>.toOption.bind (·.getObjValAs? String "commit" |>.toOption)) == some "abc"
