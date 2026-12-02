import Tribrach.Evidence

/-!
Writes and checks `tests/conformance/evidence.json`: how evidence combines
and how claims are keyed, as `Tribrach.Evidence` does it, so instruments and
CI scripts that write or compare reports agree with core.

From the repository root:

* `lake env lean --run tools/EvidenceCases.lean` checks the committed file;
* `lake env lean --run tools/EvidenceCases.lean write` rewrites it.

`combine` lists every list of up to two levels, and some of three, with
`Level.best` (several pieces for one claim) and `Level.all` (a claim that
needs them all). `reports` are `tribrach.evidence.v1` documents with their
overall level, each claim's key, and the keys used twice. `diffs` pair a
base and a head report with `diffJson` (`tribrach.evidence-diff.v1`).
`owners` is an owners file with lookups, and `ownedDiff` a diff with it.
-/

open Lean (Json)
open Tribrach Evidence

def path : System.FilePath := "tests/conformance/evidence.json"

def levelsJson (ls : List Level) : Json := Json.arr (ls.map (Json.str ·.name)).toArray

def combineCases : List (List Level) :=
  [[]] ++ Level.all_levels.map (fun l => [l]) ++
  Level.all_levels.flatMap (fun a => Level.all_levels.map (fun b => [a, b])) ++
  [[.tested, .refuted, .proved], [.assumed, .checked, .observed], [.proved, .proved, .tested]]

def combineJson (ls : List Level) : Json :=
  Json.mkObj [("pieces", levelsJson ls), ("best", Json.str (Level.best ls).name),
    ("all", Json.str (Level.all ls).name)]

def meters : Contract :=
  { id := ⟨"meters.start"⟩, leanName := "Meters.start", revision := 2, stamp := "0123456789abcdef" }

def seats : Claim :=
  { subject := "Seats", statement := "At most two seats are taken.", level := .checked
    source := "rule cards", scope := some "12 situations, up to 3 actions" }

def tickets : Claim :=
  { subject := "Tickets", statement := "Every ticket has a seat.", level := .tested, source := "vectors (40 cases)" }

def race : Claim :=
  { subject := "Read, then write", statement := "Read, then write: no race between concurrent operations"
    level := .refuted, source := "interleaving search", trace := ["start from 1 seat taken", "book (1): read 1", "book (2): read 1"] }

def reports : List (String × String × Report) := [
  ("empty", "no claims: the report supports everything it says, which is nothing",
    { title := "Nothing yet", sections := [] }),
  ("weakest", "the weakest claim decides the overall level",
    { title := "Rules", sections := [{ name := "Rules", claims := [seats, tickets] }] }),
  ("refuted", "one refutation makes the whole report refuted",
    { title := "Races", sections := [{ name := "Rules", claims := [seats] }, { name := "Running at the same time", claims := [race] }] }),
  ("contract", "a claim tied to a contract is keyed by its id, whatever its section",
    { title := "Contracts", sections := [{ name := "Compatibility", claims := [
      Claim.ofRevision meters { id := ⟨"meters.start"⟩, revision := 2, compat := .checked "theorem `v2_serves_v1`", stamp := some "0123456789abcdef" }] }] }),
  ("stale", "a revision record made at another stamp is unknown",
    { title := "Contracts", sections := [{ name := "Compatibility", claims := [
      Claim.ofRevision meters { id := ⟨"meters.start"⟩, revision := 2, compat := .checked "theorem `v2_serves_v1`", stamp := some "ffffffffffffffff" }] }] }),
  ("same-subject", "the same subject in two sections gives two keys",
    { title := "Two sections", sections := [{ name := "A", claims := [seats] }, { name := "B", claims := [seats] }] }),
  ("duplicate", "two claims about one contract share a key, which a report refuses (TR0601)",
    { title := "Twice", sections := [{ name := "A", claims := [seats.about meters] }, { name := "B", claims := [tickets.about meters] }] }),
  ("provenance", "what produced a printed report",
    { title := "Rules", sections := [{ name := "Rules", claims := [seats] }]
      provenance := some { commit := some "8f3c2a1", core := some "64e8f2ff92502adaf114419ad5b6d21e34d40816", lean := "4.36.0", tools := [("tribrach-go", "0.1.0")] } })]

def gate : Claim := { subject := "Gate", statement := "The gate opens only after payment.", level := .proved, source := "theorem `Gate.pays`" }

def withLevel (c : Claim) (l : Level) : Claim := { c with level := l }

def rev (n : Nat) (stamp : String) : Claim :=
  Claim.ofRevision { meters with revision := n, stamp } { id := ⟨"meters.start"⟩, revision := n, compat := .checked "theorem `v2_serves_v1`", stamp := some stamp }

def one (claims : List Claim) : Report := { title := "Change", sections := [{ name := "Rules", claims }] }

def diffs : List (String × String × Report × Report) := [
  ("same", "the same report: nothing changed", one [seats, tickets], one [seats, tickets]),
  ("weaker", "a checked claim now only tested is weaker", one [seats, tickets], one [withLevel seats .tested, tickets]),
  ("refuted", "a claim refuted now is refuted, not just weaker", one [seats, gate], one [seats, withLevel gate .refuted]),
  ("still-refuted", "a claim refuted in both didn't change", one [race], one [race]),
  ("stronger", "a tested claim now proved is stronger", one [tickets], one [withLevel tickets .proved]),
  ("added-removed", "claims only in the base are removed, only in the head added", one [seats, tickets], one [tickets, gate]),
  ("revised", "a new contract revision is revised, even at the same level", one [rev 2 "0123456789abcdef"], one [rev 3 "fedcba9876543210"]),
  ("revised-weaker", "a revision that loses its proof is revised and weaker", one [rev 2 "0123456789abcdef"],
    one [{ rev 3 "fedcba9876543210" with level := .tested, source := "exchanges" }]),
  ("moved", "a contract claim moved to another section is the same claim",
    { title := "Change", sections := [{ name := "Compatibility", claims := [rev 2 "0123456789abcdef"] }] },
    { title := "Change", sections := [{ name := "Contracts", claims := [rev 2 "0123456789abcdef"] }] })]

def ownerRules : List OwnerRule := [
  { pattern := "*", owners := ["maintainers"] },
  { pattern := "meters.*", owners := ["parking-team"] },
  { pattern := "meters.start", owners := ["parking-team", "payments-team"] },
  { pattern := "gate", owners := ["site-team"] }]

def lookups : List (Option String) :=
  [none, some "meters.start", some "meters.stop", some "meters", some "gate", some "gates", some "zones.open"]

def ownersJson : Json := Json.mkObj [
  ("file", Json.mkObj [("format", Json.str "tribrach.owners.v1"),
    ("rules", Json.arr (ownerRules.map fun r => Json.mkObj [("match", Json.str r.pattern), ("owners", strs r.owners)]).toArray)]),
  ("lookups", Json.arr (lookups.map fun c => Json.mkObj [("contract", (c.map Json.str).getD Json.null),
    ("owners", strs (ownersOf ownerRules c))]).toArray)]

def ownedBase : Report :=
  { title := "Change", sections := [{ name := "Rules", claims := [seats, tickets] }, { name := "Compatibility", claims := [rev 2 "0123456789abcdef"] }] }

def ownedHead : Report :=
  { title := "Change", sections := [{ name := "Rules", claims := [withLevel seats .proved, withLevel tickets .assumed] },
    { name := "Compatibility", claims := [rev 3 "fedcba9876543210"] }] }

def reportCase (id about : String) (r : Report) : Json :=
  Json.mkObj [("id", Json.str id), ("about", Json.str about), ("report", r.toJson),
    ("expect", Json.mkObj [("level", Json.str r.level.name),
      ("keys", Json.arr (r.keyed.map (Json.str ·.1)).toArray),
      ("duplicates", Json.arr (r.duplicateKeys.map Json.str).toArray)])]

def file : Json := Json.mkObj [
  ("format", Json.str "tribrach.conformance.evidence.v1"),
  ("about", Json.str "How evidence combines and how claims are keyed, and how two reports compare. combine: Level.best (a refutation wins, else the strongest piece; unknown with none) and Level.all (the weakest; proved with none). reports: tribrach.evidence.v1 documents with the overall level (Level.all of the claims), each claim's key in order (contract:<id>, else <section>/<subject>) and the keys used more than once. diffs: base and head reports and their tribrach.evidence-diff.v1 (claims matched by key; refuted when newly refuted, else weaker or stronger by level; revised when the revision or stamp changed; removed, added; unchanged claims left out; base order, then new claims). owners: a tribrach.owners.v1 file (match an exact contract id, a prefix ending in *, or * for every claim including those without a contract; the last matching rule wins) and lookups; ownedDiff: a diff with those owners. Written by tools/EvidenceCases.lean."),
  ("levels", levelsJson Level.all_levels),
  ("combine", Json.arr (combineCases.map combineJson).toArray),
  ("reports", Json.arr (reports.map fun (i, a, r) => reportCase i a r).toArray),
  ("diffs", Json.arr (diffs.map fun (i, a, b, h) => Json.mkObj [("id", Json.str i), ("about", Json.str a),
    ("base", b.toJson), ("head", h.toJson), ("expect", diffJson b h)]).toArray),
  ("owners", ownersJson),
  ("ownedDiff", Json.mkObj [("about", Json.str "a diff with the owners file above: each entry names its owners, and approvals lists who is asked for weaker, refuted, removed or revised claims, sorted"),
    ("base", ownedBase.toJson), ("head", ownedHead.toJson), ("expect", diffJson ownedBase ownedHead ownerRules)])]

def main (args : List String) : IO UInt32 := do
  let text := file.pretty ++ "\n"
  if args == ["write"] then
    IO.FS.writeFile path text
    IO.println s!"wrote {path}: {combineCases.length} combinations, {reports.length} reports, {diffs.length} diffs"
    return 0
  let current ← IO.FS.readFile path
  if current == text then
    IO.println s!"ok   {path}: matches Tribrach.Evidence"
    return 0
  IO.eprintln s!"{path} is out of date; run `lake env lean --run tools/EvidenceCases.lean write`"
  return 1
