import Lean
import Tribrach.Contract
import Tribrach.Interleave

/-!
# Evidence and verification reports

Tribrach produces several kinds of evidence: theorems, exhaustive searches,
replayed vectors, conformance runs, findings. A report has to say what each
claim rests on without overstating it, so every report uses one vocabulary,
weakest to strongest:

| Level | Meaning |
| --- | --- |
| `refuted` | A counterexample or failed check exists. It overrides everything else. |
| `unknown` | Nothing establishes the claim. |
| `assumed` | Someone states it; no tool has established it. |
| `observed` | Measured in a running system, at one time. |
| `tested` | Cases passed: vectors, conformance runs, a host's test suite. |
| `checked` | True in every case of a stated, finite scope (a search with a bound). |
| `proved` | A Lean theorem, for every case. |

Contract records keep their own words for compatibility; `Level.ofCompat`
maps them: `checked` (a theorem) is `proved`, `tested` is `tested`,
`declared` is `assumed`, `structural` is `unknown`, `refuted` is `refuted`.

Two rules combine evidence, and both are proved never to strengthen a
claim:

* **Several pieces for one claim** (`Level.best`): a refutation wins,
  otherwise the strongest piece counts. The result is always one of the
  pieces (`best_mem`), so a passing test can't make anything `proved`.
* **A claim that needs several others** (`Level.all`): the weakest one
  decides (`all_le`).

A `Report` holds sections of claims and renders as Markdown, for a pull
request, and as `tribrach.evidence.v1` JSON. `Claim.ofProof` can only be
built from a proof term, so a `proved` claim always has one behind it.
-/

open Lean

namespace Tribrach
namespace Evidence

inductive Level where
  | refuted | unknown | assumed | observed | tested | checked | proved
  deriving DecidableEq, Repr, Inhabited

def Level.rank : Level → Nat
  | .refuted => 0 | .unknown => 1 | .assumed => 2 | .observed => 3
  | .tested => 4 | .checked => 5 | .proved => 6

def Level.name : Level → String
  | .refuted => "refuted" | .unknown => "unknown" | .assumed => "assumed"
  | .observed => "observed" | .tested => "tested" | .checked => "checked" | .proved => "proved"

def Level.all_levels : List Level := [.refuted, .unknown, .assumed, .observed, .tested, .checked, .proved]

def Level.ofCompat : Compat → Level
  | .refuted _ => .refuted
  | .structural => .unknown
  | .declared _ => .assumed
  | .tested _ => .tested
  | .checked _ => .proved

/-- The stronger of two levels; a refutation wins. -/
def Level.max (a b : Level) : Level :=
  if a = .refuted ∨ b = .refuted then .refuted
  else if a.rank ≥ b.rank then a else b

/-- The weaker of two levels. -/
def Level.min (a b : Level) : Level := if a.rank ≤ b.rank then a else b

/-- Several pieces of evidence for one claim. -/
def Level.best : List Level → Level
  | [] => .unknown
  | l :: ls => ls.foldl Level.max l

/-- A claim that needs every one of these. -/
def Level.all : List Level → Level
  | [] => .proved
  | l :: ls => ls.foldl Level.min l

theorem Level.max_mem (a b : Level) : a.max b = a ∨ a.max b = b := by
  unfold Level.max
  by_cases ha : a = .refuted
  · simp [ha]
  · by_cases hb : b = .refuted
    · simp [hb]
    · by_cases h : a.rank ≥ b.rank <;> simp [ha, hb, h]

theorem foldl_max_mem (l : Level) (ls : List Level) :
    ls.foldl Level.max l = l ∨ ls.foldl Level.max l ∈ ls := by
  induction ls generalizing l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (l.max x) with h | h
    · rcases Level.max_mem l x with h' | h'
      · left; rw [h, h']
      · right; left; rw [h, h']
    · right; right; exact h

/-- **Combining never invents evidence.** The level for a claim is always
one of the levels it was given. -/
theorem best_mem (ls : List Level) (h : ls ≠ []) : Level.best ls ∈ ls := by
  match ls, h with
  | l :: ls, _ =>
    rcases foldl_max_mem l ls with h | h
    · simp [Level.best, h]
    · simp [Level.best, h]

theorem foldl_max_refuted (l : Level) (ls : List Level) (h : l = .refuted) :
    ls.foldl Level.max l = .refuted := by
  induction ls generalizing l with
  | nil => simpa
  | cons x xs ih => exact ih _ (by subst h; simp [Level.max])

/-- **A refutation always wins.** -/
theorem best_refuted (ls : List Level) (h : Level.refuted ∈ ls) : Level.best ls = .refuted := by
  match ls with
  | l :: ls =>
    simp only [Level.best]
    induction ls generalizing l with
    | nil => simp at h; simp [h]
    | cons x xs ih =>
      simp only [List.foldl_cons]
      simp only [List.mem_cons] at h
      rcases h with h | h | h
      · exact foldl_max_refuted _ _ (by subst h; simp [Level.max])
      · exact foldl_max_refuted _ _ (by subst h; simp [Level.max])
      · exact ih _ (by simp [h])

theorem foldl_min_le (l : Level) (ls : List Level) :
    (ls.foldl Level.min l).rank ≤ l.rank ∧ ∀ x ∈ ls, (ls.foldl Level.min l).rank ≤ x.rank := by
  induction ls generalizing l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (l.min x)
    have hl : (l.min x).rank ≤ l.rank := by unfold Level.min; split <;> omega
    have hx : (l.min x).rank ≤ x.rank := by unfold Level.min; split <;> omega
    refine ⟨Nat.le_trans h1 hl, fun y hy => ?_⟩
    rcases hy with e | hy
    · subst e; exact Nat.le_trans h1 hx
    · exact h2 y hy

/-- **A conclusion is no stronger than any premise.** -/
theorem all_le (ls : List Level) (x : Level) (hx : x ∈ ls) : (Level.all ls).rank ≤ x.rank := by
  match ls with
  | l :: ls =>
    simp only [Level.all]
    simp only [List.mem_cons] at hx
    rcases hx with h | h
    · subst h; exact (foldl_min_le _ _).1
    · exact (foldl_min_le _ _).2 x h

/-! ## Claims and reports -/

structure Claim where
  /-- What the claim is about: a Lean definition, a contract id, a rule. -/
  subject : String
  /-- The claim, in plain English. -/
  statement : String
  level : Level
  /-- Where the evidence comes from: a theorem, a file and case count, a search. -/
  source : String
  /-- The scope a `checked` or `tested` claim holds in. -/
  scope : Option String := none
  /-- For a refutation: the counterexample, one line per step. -/
  trace : List String := []
  /-- The contract the claim is about, if any, with its revision and stamp
  when the report was made. Reports from two commits match claims by
  `Claim.key`, so this is what lets a claim be followed across commits. -/
  contract : Option String := none
  revision : Option Nat := none
  stamp : Option String := none
  /-- For a refutation: what fixes it, in plain words, such as the design
  that closes a race. A pull request comment shows it as "what to do". -/
  fix : Option String := none
  /-- The claim as a reviewer would put it, for a heading: the rule at
  stake rather than the design's name, such as "No seat is sold twice
  (when operations run at once)". -/
  headline : Option String := none

/-- A `proved` claim. It takes the proof itself, so it can't be made
without one. -/
def Claim.ofProof (subject statement theorem_ : String) {p : Prop} (_proof : p) : Claim :=
  { subject, statement, level := .proved, source := s!"theorem `{theorem_}`" }

/-- Tie a claim to a contract: its id, current revision and stamp. -/
def Claim.about (c : Claim) (k : Contract) : Claim :=
  { c with contract := some k.id.value, revision := some k.revision, stamp := some k.stamp }

/-- The claim a revision record makes: that revision `r.revision` of the
contract keeps compatibility with the one before, at the record's level
(`Level.ofCompat`). A record whose stamp no longer matches the contract
(`Revision.stale`) is `unknown`: its evidence was for another definition. -/
def Claim.ofRevision (k : Contract) (r : Revision) : Claim :=
  let stale := match r.stamp with
    | some st => r.revision == k.revision && st != k.stamp
    | none => false
  let (level, source) : Level × String := match r.compat with
    | .refuted e => (.refuted, e)
    | .structural => (.unknown, "structural only")
    | .declared n => (.assumed, n)
    | .tested suite => (.tested, suite)
    | .checked e => (.proved, e)
  { subject := k.id.value
    statement := s!"revision {r.revision} of {k.id.value} keeps compatibility with revision {r.revision - 1}"
    level := if stale then .unknown else level
    source := if stale then s!"{source} (stale: recorded at stamp {r.stamp.getD ""}, now {k.stamp})" else source
    contract := some k.id.value, revision := some r.revision, stamp := some k.stamp }

structure Section where
  name : String
  claims : List Claim

/-- What produced a report: the commit it describes, the core revision the
project pins (from its `lake-manifest.json`), the Lean version, and other
tools by name and version (instruments, adapters, the caller's own). -/
structure Provenance where
  commit : Option String := none
  core : Option String := none
  lean : String := Lean.versionString
  tools : List (String × String) := []

structure Report where
  title : String
  sections : List Section
  provenance : Option Provenance := none

def Report.claims (r : Report) : List Claim := r.sections.flatMap (·.claims)

/-- How a claim is matched across reports: by its contract id when it has
one, otherwise by section and subject. -/
def Claim.key (sectionName : String) (c : Claim) : String :=
  match c.contract with
  | some id => s!"contract:{id}"
  | none => s!"{sectionName}/{c.subject}"

/-- The key a claim had before it named a contract: section and subject.
A claim that gains a contract id keeps answering to it (`diff` reports it
as `keyed`, and readiness specs find it), so adopting contract ids doesn't
break a claim's history. -/
def Claim.plainKey (sectionName : String) (c : Claim) : String := s!"{sectionName}/{c.subject}"

/-- Every claim with its key and plain key, in report order. -/
def Report.keyedPlain (r : Report) : List (String × String × Claim) :=
  r.sections.flatMap fun s => s.claims.map fun c => (Claim.key s.name c, Claim.plainKey s.name c, c)

/-- Every claim with its key, in report order. -/
def Report.keyed (r : Report) : List (String × Claim) :=
  r.sections.flatMap fun s => s.claims.map fun c => (Claim.key s.name c, c)

/-- Keys used by more than one claim, which a diff couldn't tell apart
(`TR0601`). -/
def Report.duplicateKeys (r : Report) : List String :=
  let ks := r.keyed.map (·.1)
  (ks.filter (fun k => (ks.filter (· == k)).length > 1)).eraseDups

/-- The level the whole report supports: the weakest claim. -/
def Report.level (r : Report) : Level := Level.all (r.claims.map (·.level))

def Report.render (r : Report) : String :=
  let count (l : Level) := (r.claims.filter (·.level == l)).length
  let summary := Level.all_levels.reverse.filterMap fun l =>
    if count l == 0 then none else some s!"{count l} {l.name}"
  let cell (s : String) := s.replace "|" "\\|"
  let lines := [s!"# {r.title}", "",
    s!"Overall: **{r.level.name}** (the weakest claim decides). {", ".intercalate summary}.", ""] ++
    r.sections.flatMap (fun sec =>
      [s!"## {sec.name}", "", "| Evidence | Claim | Source |", "| --- | --- | --- |"] ++
      sec.claims.map (fun c =>
        s!"| {c.level.name.toUpper} | {cell c.statement} | {cell c.source}{(c.scope.map (fun s => s!" ({cell s})")).getD ""} |") ++
      [""] ++
      (sec.claims.filter (!·.trace.isEmpty)).flatMap (fun c =>
        [s!"**{c.statement}**: counterexample", ""] ++ c.trace.map (fun l => s!"1. {l}") ++ [""] ++
        (c.fix.map (fun f => [s!"Fix: {f}", ""])).getD [])) ++
    ["Levels, weakest to strongest: refuted, unknown, assumed, observed, tested, checked (every case within a stated scope), proved (a Lean theorem).", ""] ++
    (match r.provenance with
     | none => []
     | some p => [s!"Produced from {(p.commit.map (s!"commit `{·}`")).getD "an unknown commit"}, core {(p.core.map (s!"`{·}`")).getD "(unpinned)"}, Lean {p.lean}{String.join (p.tools.map fun (n, v) => s!", {n} {v}")}.", ""])
  "\n".intercalate lines

def Claim.toJson (c : Claim) : Json :=
  Json.mkObj ([("subject", Json.str c.subject), ("statement", Json.str c.statement),
    ("level", Json.str c.level.name), ("source", Json.str c.source)] ++
    (c.scope.map (fun s => [("scope", Json.str s)])).getD [] ++
    (if c.trace.isEmpty then [] else [("trace", Json.arr (c.trace.map Json.str).toArray)]) ++
    (c.contract.map (fun s => [("contract", Json.str s)])).getD [] ++
    (c.revision.map (fun n => [("revision", (n : Json))])).getD [] ++
    (c.stamp.map (fun s => [("stamp", Json.str s)])).getD [] ++
    (c.fix.map (fun s => [("fix", Json.str s)])).getD [] ++
    (c.headline.map (fun s => [("headline", Json.str s)])).getD [])

def Provenance.toJson (p : Provenance) : Json :=
  Json.mkObj ((p.commit.map (fun s => [("commit", Json.str s)])).getD [] ++
    (p.core.map (fun s => [("core", Json.str s)])).getD [] ++
    [("lean", Json.str p.lean), ("tools", Json.mkObj (p.tools.map fun (n, v) => (n, Json.str v)))])

def Report.toJson (r : Report) : Json :=
  Json.mkObj [("format", "tribrach.evidence.v1"), ("title", Json.str r.title),
    ("level", Json.str r.level.name),
    ("sections", Json.arr (r.sections.map (fun s => Json.mkObj [("name", Json.str s.name),
      ("claims", Json.arr (s.claims.map Claim.toJson).toArray)])).toArray)] |>.mergeObj
    (Json.mkObj ((r.provenance.map (fun p => [("provenance", p.toJson)])).getD []))

/-- The core revision a project pins: the `rev` of the `tribrach` package
in `lake-manifest.json` in the current directory, if there is one. -/
def coreRevision : IO (Option String) := do
  let some text ← (some <$> IO.FS.readFile "lake-manifest.json").catchExceptions (fun _ => pure none)
    | return none
  let .ok j := Json.parse text | return none
  let .ok (.arr pkgs) := j.getObjVal? "packages" | return none
  for p in pkgs do
    if let .ok "tribrach" := p.getObjValAs? String "name" then
      if let .ok rev := p.getObjValAs? String "rev" then return some rev
  return none

/-! ## Reading reports back -/

def Level.ofName? (s : String) : Option Level := Level.all_levels.find? (·.name == s)

def Claim.fromJson? (j : Json) : Except String Claim := do
  let str (k : String) : Except String String := j.getObjValAs? String k
  let opt (k : String) : Option String := (j.getObjValAs? String k).toOption
  let levelName ← str "level"
  let some level := Level.ofName? levelName | throw s!"unknown level {levelName}"
  let trace := match j.getObjValAs? (Array String) "trace" with
    | .ok t => t.toList
    | .error _ => []
  return { subject := ← str "subject", statement := ← str "statement", level, source := ← str "source"
           scope := opt "scope", trace, contract := opt "contract"
           revision := (j.getObjValAs? Nat "revision").toOption, stamp := opt "stamp", fix := opt "fix", headline := opt "headline" }

/-- Read a `tribrach.evidence.v1` document. Provenance isn't read back:
a diff compares claims. -/
def Report.fromJson? (j : Json) : Except String Report := do
  let fmt ← j.getObjValAs? String "format"
  if fmt != "tribrach.evidence.v1" then throw s!"format {fmt}, want tribrach.evidence.v1"
  let secs ← j.getObjValAs? (Array Json) "sections"
  let sections ← secs.toList.mapM fun s => do
    let claims ← s.getObjValAs? (Array Json) "claims"
    return { name := ← s.getObjValAs? String "name", claims := ← claims.toList.mapM Claim.fromJson? : Section }
  return { title := ← j.getObjValAs? String "title", sections }

/-! ## Comparing two reports

A pull request's report (the head) is compared with its base branch's.
Claims are matched by `Claim.key`. -/

inductive Change where
  /-- Weaker than in the base (by `Level.rank`), but not refuted. -/
  | weaker
  /-- Refuted now, and not refuted in the base (or not in it at all: a new
  claim that is refuted is `refuted` and `added`). -/
  | refuted
  | stronger
  /-- The contract's revision or stamp changed. -/
  | revised
  /-- The claim gained or lost a contract id, so its key changed: matched
  by section and subject (`Claim.plainKey`). -/
  | keyed
  | added
  | removed
  deriving DecidableEq, Repr

def Change.name : Change → String
  | .weaker => "weaker" | .refuted => "refuted" | .stronger => "stronger"
  | .revised => "revised" | .keyed => "keyed" | .added => "added" | .removed => "removed"

def Change.all : List Change := [.refuted, .weaker, .revised, .keyed, .removed, .added, .stronger]

def Change.ofName? (s : String) : Option Change := Change.all.find? (·.name == s)

structure Entry where
  key : String
  /-- For a `keyed` entry, the base claim's key. -/
  previous : Option String := none
  base : Option Claim
  head : Option Claim
  changes : List Change

/-- How one claim's level changed, if at all. -/
def levelChange (b h : Claim) : List Change :=
  if h.level == .refuted && b.level != .refuted then [.refuted]
  else if h.level.rank < b.level.rank then [.weaker]
  else if b.level.rank < h.level.rank then [.stronger] else []

/-- How one claim changed, if at all. -/
def classify (b h : Claim) : List Change :=
  levelChange b h ++
  (if b.revision != h.revision || b.stamp != h.stamp then [.revised] else [])

def lookup (k : String) (cs : List (String × Claim)) : Option Claim := (cs.find? (·.1 == k)).map (·.2)

/-- Claims whose key is only in the base (`gone`) and only in the head
(`new`) are matched when they share section and subject and one of the two
has no contract: the claim gained or lost its contract id. Each head claim
matches at most one base claim, the first. Returns (base key, head key). -/
def rekeyed (base head : Report) : List (String × String) :=
  let bks := base.keyed.map (·.1)
  let hks := head.keyed.map (·.1)
  let gone := base.keyedPlain.filter fun (k, _, _) => !hks.contains k
  let new := head.keyedPlain.filter fun (k, _, _) => !bks.contains k
  (gone.foldl (fun (acc : List (String × String)) (k, p, b) =>
    match new.find? fun (hk, hp, h) => hp == p && (b.contract.isNone || h.contract.isNone) &&
        !(acc.any (·.2 == hk)) with
    | some (hk, _, _) => acc ++ [(k, hk)]
    | none => acc) [])

/-- One entry per changed claim: base order first (changed, re-keyed and
removed claims), then claims new in the head. Unchanged claims are left
out. A re-keyed claim (`rekeyed`) is one entry under its head key, `keyed`
plus any change of level; its revision and stamp aren't compared, since one
side has none. -/
def diff (base head : Report) : List Entry :=
  let bs := base.keyed
  let hs := head.keyed
  let rk := rekeyed base head
  (bs.filterMap fun (k, b) => match lookup k hs with
    | some h => if (classify b h).isEmpty then none else some ⟨k, none, some b, some h, classify b h⟩
    | none => match rk.find? (·.1 == k) >>= fun (_, hk) => (lookup hk hs).map (hk, ·) with
      | some (hk, h) => some ⟨hk, some k, some b, some h, levelChange b h ++ [.keyed]⟩
      | none => some ⟨k, none, some b, none, [.removed]⟩) ++
  (hs.filterMap fun (k, h) =>
    if (lookup k bs).isNone && !(rk.any (·.2 == k)) then
      some ⟨k, none, none, some h, (if h.level == .refuted then [.refuted] else []) ++ [.added]⟩
    else none)

theorem classify_weaker (b h : Claim) (hw : h.level.rank < b.level.rank) :
    .weaker ∈ classify b h ∨ .refuted ∈ classify b h := by
  unfold classify levelChange
  by_cases hr : (h.level == .refuted && b.level != .refuted) = true
  · right; simp [hr]
  · by_cases hlt : h.level.rank < b.level.rank
    · left; simp [hr, hlt]
    · exact absurd hw hlt

/-- **No weakened claim goes unreported.** If a claim in the base is
weaker in the head, the diff has an entry for its key saying it is weaker
or refuted. -/
theorem diff_reports_weaker (base head : Report) (k : String) (b h : Claim)
    (hb : (k, b) ∈ base.keyed) (hh : lookup k head.keyed = some h)
    (hw : h.level.rank < b.level.rank) :
    ∃ e ∈ diff base head, e.key = k ∧ (.weaker ∈ e.changes ∨ .refuted ∈ e.changes) := by
  have hne : (classify b h).isEmpty = false := by
    rcases classify_weaker b h hw with m | m <;>
      (cases hc : classify b h with
       | nil => simp [hc] at m
       | cons _ _ => rfl)
  refine ⟨⟨k, none, some b, some h, classify b h⟩, ?_, rfl, classify_weaker b h hw⟩
  unfold diff
  apply List.mem_append_left
  rw [List.mem_filterMap]
  exact ⟨(k, b), hb, by simp [hh, hne]⟩

/-- The keys whose entries have any of these changes. -/
def failing (entries : List Entry) (on : List Change) : List String :=
  (entries.filter (fun e => e.changes.any on.contains)).map (·.key)

/-! ## Owners

A project can say who owns its contracts, so a host (a CI step, a review
app) can ask an owner to approve a change that weakens a claim or changes a
contract's revision. Core only says who owns what; it never enforces
approval.

The owners file, `tribrach.owners.v1`, is an ordered list of rules. A rule's
`match` is a contract id (`meters.start`), a prefix ending in `*`
(`meters.*`), or `*` alone, which also covers claims without a contract. As
in a CODEOWNERS file, the last rule that matches wins. -/

structure OwnerRule where
  pattern : String
  owners : List String

/-- A pattern without its last character. -/
def OwnerRule.stem (r : OwnerRule) : String := String.ofList r.pattern.toList.dropLast

def OwnerRule.matches (r : OwnerRule) (contract : Option String) : Bool :=
  r.pattern == "*" ||
    match contract with
    | some id => if r.pattern.endsWith "*" then id.startsWith r.stem else id == r.pattern
    | none => false

/-- The owners of a claim's contract: the last matching rule's, or none. -/
def ownersOf (rules : List OwnerRule) (contract : Option String) : List String :=
  match (rules.filter (·.matches contract)).getLast? with
  | some r => r.owners
  | none => []

/-- **The last matching rule wins.** -/
theorem ownersOf_last (rules : List OwnerRule) (r : OwnerRule) (c : Option String)
    (h : r.matches c = true) : ownersOf (rules ++ [r]) c = r.owners := by
  simp [ownersOf, List.filter_append, h]

/-- A rule after every match changes nothing for claims it doesn't match. -/
theorem ownersOf_skip (rules : List OwnerRule) (r : OwnerRule) (c : Option String)
    (h : r.matches c = false) : ownersOf (rules ++ [r]) c = ownersOf rules c := by
  simp [ownersOf, List.filter_append, h]

/-- Changes an owner should approve: a claim got weaker, was refuted or
removed, or its contract's revision or stamp changed. -/
def Change.needsOwner : Change → Bool
  | .weaker | .refuted | .removed | .revised => true
  | .keyed | .added | .stronger => false

def Entry.contract (e : Entry) : Option String := (e.head <|> e.base).bind (·.contract)

/-- Owners whose approval the diff asks for, sorted, without repeats. -/
def approvals (rules : List OwnerRule) (entries : List Entry) : List String :=
  let os := (entries.filter (·.changes.any Change.needsOwner)).flatMap (ownersOf rules ·.contract)
  (os.eraseDups.toArray.qsort (· < ·)).toList

def OwnerRule.issues (r : OwnerRule) : List String :=
  (if r.pattern.isEmpty then ["a rule with an empty match"] else []) ++
  (if r.stem.toList.contains '*' then [s!"{r.pattern}: `*` may only end a match"] else []) ++
  (if r.owners.isEmpty || r.owners.any (·.isEmpty) then [s!"{r.pattern}: owners must be a non-empty list of names"] else [])

/-- Read a `tribrach.owners.v1` file. -/
def ownersFromJson? (j : Json) : Except String (List OwnerRule) := do
  let fmt ← j.getObjValAs? String "format"
  if fmt != "tribrach.owners.v1" then throw s!"format {fmt}, want tribrach.owners.v1"
  let rs ← j.getObjValAs? (Array Json) "rules"
  let rules ← rs.toList.mapM fun r => do
    return { pattern := ← r.getObjValAs? String "match", owners := (← r.getObjValAs? (Array String) "owners").toList : OwnerRule }
  let problems := rules.flatMap OwnerRule.issues
  if !problems.isEmpty then throw ("; ".intercalate problems)
  return rules

def readOwners (path : String) : IO (List OwnerRule) := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  match ownersFromJson? j with
  | .ok r => pure r
  | .error e => throw (IO.userError s!"TR0604 {path} isn't a tribrach.owners.v1 file: {e}; Lean: Tribrach.Evidence.ownersFromJson?; fix: see schema/owners.schema.json")

def Claim.brief (c : Claim) : Json :=
  Json.mkObj ([("level", Json.str c.level.name), ("statement", Json.str c.statement)] ++
    (c.revision.map (fun n => [("revision", (n : Json))])).getD [] ++
    (c.stamp.map (fun s => [("stamp", Json.str s)])).getD [])

def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray

def Entry.toJson (e : Entry) (owners : List String := []) : Json :=
  Json.mkObj ([("key", Json.str e.key)] ++ (e.previous.map (fun p => [("previous", Json.str p)])).getD [] ++
    [("changes", strs (e.changes.map (·.name)))] ++
    (e.base.map (fun c => [("base", c.brief)])).getD [] ++
    (e.head.map (fun c => [("head", c.brief)])).getD [] ++
    (if owners.isEmpty then [] else [("owners", strs owners)]))

/-- The diff as `tribrach.evidence-diff.v1`. With owner rules, each entry
names its owners and `approvals` lists the owners asked to approve. -/
def diffJson (base head : Report) (rules : List OwnerRule := []) : Json :=
  let es := diff base head
  let count (c : Change) := (es.filter (·.changes.contains c)).length
  Json.mkObj ([("format", Json.str "tribrach.evidence-diff.v1"),
    ("base", Json.mkObj [("title", Json.str base.title), ("level", Json.str base.level.name)]),
    ("head", Json.mkObj [("title", Json.str head.title), ("level", Json.str head.level.name)]),
    ("counts", Json.mkObj (Change.all.map fun c => (c.name, (count c : Json)))),
    ("entries", Json.arr (es.map (fun e => e.toJson (ownersOf rules e.contract))).toArray)] ++
    (if rules.isEmpty then [] else [("approvals", strs (approvals rules es))]))

def renderDiff (base head : Report) (rules : List OwnerRule := []) : String :=
  let es := diff base head
  let cell (s : String) := s.replace "|" "\\|"
  let lvl (c : Option Claim) := (c.map (fun c => s!"{c.level.name}{(c.revision.map (s!" (rev {·})")).getD ""}")).getD "—"
  let lines := [s!"# Evidence changes: {head.title}", "",
    s!"Overall: **{base.level.name}** → **{head.level.name}**.", ""] ++
    (if es.isEmpty then ["No claim changed.", ""] else
      (if rules.isEmpty then ["| Change | Claim | Base | Head |", "| --- | --- | --- | --- |"]
       else ["| Change | Claim | Base | Head | Owners |", "| --- | --- | --- | --- | --- |"]) ++
      es.map (fun e =>
        let st := ((e.head <|> e.base).map (·.statement)).getD e.key
        let own := if rules.isEmpty then "" else s!" {cell (", ".intercalate (ownersOf rules e.contract))} |"
        s!"| {", ".intercalate (e.changes.map (·.name))} | {cell st} | {lvl e.base} | {lvl e.head} |{own}") ++ [""]) ++
    (let a := approvals rules es
     if a.isEmpty then [] else [s!"Approval asked from: {", ".intercalate a}.", ""])
  "\n".intercalate lines

/-! ## The pull request comment

`report diff --comment` writes what a reviewer reads on a pull request: for
each change an owner should approve, which rule it is in plain words, what
changed, the shortest failing case when the evidence has one, and what to
do. Proof and definition names stay out of it; the JSON diff has them. -/

/-- What a reviewer can do about one change, in plain words. -/
def Change.advice : Change → String
  | .refuted => "Fix the code so this case passes. If the rule itself changed on purpose, change the rule and ask its owners to approve."
  | .weaker => "Bring the evidence back (re-run the check or restore the proof), or ask the rule's owners to approve the weaker evidence."
  | .removed => "Put the claim back, or ask the rule's owners to approve dropping it."
  | .revised => "The rule's definition changed. Its owners should confirm the new version still means what they expect."
  | .keyed | .added | .stronger => ""

/-- Where evidence comes from, without Lean names: a proof is "a proof". -/
def plainSource (c : Claim) : String :=
  let src := if c.source.startsWith "theorem" then "a machine-checked proof" else c.source
  match c.scope with
  | some sc => s!"{src} ({sc})"
  | none => src

/-- One change as a sentence: "was checked, now refuted". -/
def Entry.what (e : Entry) : String :=
  match e.base, e.head with
  | some b, some h =>
    let lvl := if b.level != h.level then s!"was {b.level.name}, now {h.level.name}" else s!"still {h.level.name}"
    let rev := match b.revision, h.revision with
      | some x, some y => if x != y then s!"; the rule is now revision {y} (was {x})" else if b.stamp != h.stamp then "; the rule's definition changed" else ""
      | _, _ => ""
    lvl ++ rev
  | some b, none => s!"removed (was {b.level.name})"
  | none, some h => s!"new, {h.level.name}"
  | none, none => ""

/-- The marker a host uses to find and update its earlier comment. -/
def commentMarker : String := "<!-- tribrach-evidence-check -->"

def renderComment (base head : Report) (rules : List OwnerRule := []) : String :=
  let es := diff base head
  let attention := es.filter (·.changes.any Change.needsOwner)
  let other := es.filter (fun e => !e.changes.any Change.needsOwner)
  let claim (e : Entry) := (e.head <|> e.base)
  let block (e : Entry) : List String :=
    let c := claim e
    let st := (c.map (·.statement)).getD e.key
    let owners := ownersOf rules e.contract
    let worst := (Change.all.find? e.changes.contains).getD .weaker
    let heading := ((c.bind (·.headline)).getD st)
    [s!"### {heading}", ""] ++
    (if heading != st then [s!"**Claim:** {st}."] else []) ++
    [s!"**What changed:** {e.what}."] ++
    ((e.head.map fun h => [s!"**Evidence:** {plainSource h}."]).getD []) ++
    (match e.head with
     | some h => if h.trace.isEmpty then [] else
        ["", "**Shortest failing case:**", ""] ++
        ((List.range h.trace.length).zip h.trace).map (fun (i, l) => s!"{i + 1}. {l}")
     | none => []) ++
    ["", s!"**What to do:** {((e.head.bind (·.fix)).filter (fun _ => worst == .refuted || worst == .weaker)).getD worst.advice}"] ++
    (if owners.isEmpty then [] else [s!"Approval needed from: {", ".intercalate owners}."]) ++ [""]
  let n := attention.length
  let lines := [commentMarker, "## Tribrach evidence check", ""] ++
    -- The overall level only matters when it moves.
    (if base.level != head.level then
      [s!"Overall evidence: was **{base.level.name}**, now **{head.level.name}**.", ""] else []) ++
    (if attention.isEmpty then
      ["No rule lost evidence. Nothing here needs an owner's approval.", ""]
     else
      [if n == 1 then "1 rule needs a look:" else s!"{n} rules need a look:", ""] ++ attention.flatMap block) ++
    (if other.isEmpty then [] else
      ["Also changed, no approval needed:", ""] ++
      other.map (fun e => s!"- {((claim e).map (·.statement)).getD e.key}: {e.what}" ++
        (if e.changes.contains .keyed then " (now tied to a contract id)" else "")) ++ [""]) ++
    -- Each rule names its owners; the summary is for more than one rule.
    (let a := approvals rules es
     if a.isEmpty || n ≤ 1 then [] else [s!"Approval asked from: {", ".intercalate a}.", ""])
  "\n".intercalate lines

def readReport (path : String) : IO Report := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  match Report.fromJson? j with
  | .ok r => pure r
  | .error e => throw (IO.userError s!"TR0602 {path} isn't a tribrach.evidence.v1 report: {e}; Lean: Tribrach.Evidence.Report.fromJson?; fix: write it with `lake exe report --json`")

/-- `diff BASE.json HEAD.json [--json | --comment] [--fail-on weaker,refuted,…] [--owners OWNERS.json]`:
what changed between two reports, and with an owners file, whose approval
each change asks for. Exits 1 when an entry has a change named in
`--fail-on`, so CI decides what blocks. -/
def diffMain (args : List String) : IO UInt32 := do
  let comment := args.contains "--comment"
  let args := args.filter (· != "--comment")
  let rec parse : List String → List String × Bool × List String × Option String
    | "--json" :: rest => let (p, _, f, o) := parse rest; (p, true, f, o)
    | "--fail-on" :: cs :: rest => let (p, j, f, o) := parse rest; (p, j, cs.splitOn "," ++ f, o)
    | "--owners" :: path :: rest => let (p, j, f, _) := parse rest; (p, j, f, some path)
    | a :: rest => let (p, j, f, o) := parse rest; (a :: p, j, f, o)
    | [] => ([], false, [], none)
  let (paths, json, failOn, ownersPath) := parse args
  let some on := failOn.mapM Change.ofName?
    | IO.eprintln s!"TR0603 --fail-on takes {", ".intercalate (Change.all.map (·.name))}"; return 2
  let [b, h] := paths
    | IO.eprintln "usage: report diff BASE.json HEAD.json [--json | --comment] [--fail-on weaker,refuted] [--owners OWNERS.json]"; return 2
  let base ← readReport b
  let head ← readReport h
  let rules ← match ownersPath with
    | some p => readOwners p
    | none => pure []
  if json then IO.println (diffJson base head rules).pretty
  else if comment then IO.print (renderComment base head rules)
  else IO.print (renderDiff base head rules)
  let bad := failing (diff base head) on
  if bad.isEmpty then return 0
  IO.eprintln s!"{bad.length} claim(s) changed in a way --fail-on names: {", ".intercalate bad}"
  return 1

/-- `report [--write PATH | --check PATH | --json] [--commit SHA] [--tool NAME=VERSION]…`.
The Markdown suits a pull request's job summary or a single comment.

Printed reports (Markdown to stdout, and `--json`) say what produced them
(`Provenance`): the commit from `--commit` or `GITHUB_SHA`, the core
revision from `lake-manifest.json`, the Lean version and each `--tool`. A
file kept in the repository (`--write`, `--check`) leaves provenance out,
since it can't name its own commit.

Fails if writing or checking fails, or if two claims share a key
(`TR0601`); a refuted claim is reported, not an error, so the caller
decides. -/
def Report.main (r : Report) (args : List String) : IO UInt32 := do
  let rec flags : List String → Option String × List (String × String) × List String
    | "--commit" :: c :: rest => let (_, t, m) := flags rest; (some c, t, m)
    | "--tool" :: nv :: rest =>
      let (c, t, m) := flags rest
      match nv.splitOn "=" with
      | n :: v :: more => (c, (n, "=".intercalate (v :: more)) :: t, m)
      | _ => (c, t, nv :: m)
    | a :: rest => let (c, t, m) := flags rest; (c, t, a :: m)
    | [] => (none, [], [])
  if let "diff" :: rest := args then return ← diffMain rest
  let (commit, tools, mode) := flags args
  let dups := r.duplicateKeys
  if !dups.isEmpty then
    IO.eprintln s!"TR0601 claims share a key, so reports can't be compared claim by claim: {", ".intercalate dups}; Lean: Tribrach.Evidence.Claim.key; fix: give each claim its own contract or subject"
    return 1
  let stamped : IO Report := do
    let commit ← match commit with
      | some c => pure (some c)
      | none => IO.getEnv "GITHUB_SHA"
    let core ← coreRevision
    pure { r with provenance := some { commit, core, tools := tools ++ ((r.provenance.map (·.tools)).getD []) } }
  match mode with
  | ["--write", path] =>
    IO.FS.writeFile path r.render
    IO.println s!"wrote {path}"
    return 0
  | ["--check", path] =>
    let current ← Spec.readPage path
    if current == r.render then
      IO.println s!"{path} is up to date"
      return 0
    IO.println s!"{path} is out of date; run `lake exe report --write {path}`. Expected:"
    IO.print r.render
    return 1
  | ["--json"] =>
    IO.println (← stamped).toJson.pretty
    return 0
  | _ =>
    IO.print (← stamped).render
    return 0

/-! ## Claims from Tribrach's own outputs -/

variable {m : Model}

/-- One claim per rule card: `checked` over the search, `refuted` where the
model breaks it, `unknown` where the rule never applies or never says no. -/
def ofCards (S : Cards.Setup m) : List Claim :=
  S.rules.map fun r =>
    let fs := S.findingsFor r
    let mine := S.mine r
    let level : Level :=
      if fs.any (·.kind == .modelViolation) then .refuted
      else if fs.any (fun f => f.kind == .neverApplies || f.kind == .neverRejects) then .unknown
      else .checked
    let trace := (mine.filter (fun c => !(r.holds c.1 c.2 (m.step c.2 c.1)))).take 1 |>.map fun c =>
      s!"from {S.showState c.1}, {S.showOp c.2} gives {S.showState (m.step c.2 c.1)}"
    let c : Claim :=
      { subject := r.name, statement := r.plain, level, source := "rule cards"
        scope := some s!"{mine.length} situations, up to {S.depth} actions"
        trace := if level == .refuted then trace else [] }
    match r.contract with
    | some k => c.about k
    | none => c

/-- One claim per requirement in a spec (`Cards.Setup.specCheck`), so a
pull request that edits a requirement without reading its rule again shows
as weaker evidence on that requirement. A current requirement has the
weakest level of the rules that state it; one changed since its rule, with
no rule, or with an open question is `unknown`, with what to do; one
declared not a rule is `assumed`, scoped by why. The subject is the
requirement's id, so a claim follows its requirement across commits. -/
def ofSpec (S : Cards.Setup m) (md : String) : List Claim :=
  let byRule := ofCards S
  (S.specCheck md).lines.map fun l =>
    let ruleLevels := l.rules.filterMap fun n => (byRule.find? (·.subject == n)).map (·.level)
    let level : Level := match l.status with
      | .current => Level.all ruleLevels
      | .notRule _ => .assumed
      | _ => .unknown
    let fix := l.status.fix l.req.id l.req.stamp
    { subject := l.req.id, statement := s!"{l.req.id}: {l.req.text}", level
      source := if l.rules.isEmpty then "spec check" else s!"spec check; rules: {", ".intercalate l.rules}"
      scope := match l.status with
        | .notRule why => some s!"not a rule: {why}"
        | .current => none
        | st => some st.name
      fix := if fix.isEmpty then none else some fix }

/-- "first", "second", … for the operations in a trace. -/
def ordinal (k : Nat) : String :=
  (["first", "second", "third", "fourth", "fifth", "sixth"][k]?).getD s!"operation {k + 1}"

/-- How a trace names operation `k`: by its name when no other operation
has it ("`read`"), else by its order among those that do ("first `append`",
"second `append`"). -/
def opLabel (names : List String) (k : Nat) : String :=
  let name := (names[k]?).getD "?"
  let same := names.countP (· == name)
  if same ≤ 1 then name else
    let before := (names.take k).countP (· == name)
    s!"{ordinal before} {name}"

/-- A sentence's first letter in upper case. -/
def capital (s : String) : String :=
  match s.toList with
  | c :: cs => String.ofList (c.toUpper :: cs)
  | [] => s

/-- The rule a race breaks, in plain words. -/
def raceRule : Cards.RaceKind → String
  | .invariant n => n
  | .notSerialisable => "running at once ends where some one-at-a-time order would"
  | .doesNotFinish => "every operation finishes"
  | .stuck => "operations never wait on each other forever"

/-- One claim per way of running: `checked` that no interleaving races, or
`refuted` with the shortest trace. A variant with a contract gives a
claim tied to it. -/
def ofRaces (S : Cards.Setup m) (C : Cards.Concurrency m) : List Claim :=
  (C.variants.zip (S.raceReports C)).map fun (v, r) =>
    let atOnce (rule : String) := some s!"{capital rule} (when operations run at once)"
    let c : Claim := match r.races.head? with
    | none =>
      { subject := r.variant, statement := s!"{r.variant}: no race between concurrent operations"
        level := .checked, source := "interleaving search"
        scope := some s!"{r.starts} start states, {C.width} operations at once, {r.visited} situations"
        headline := if C.invariants.isEmpty then none else atOnce ("; ".intercalate (C.invariants.map (·.1))) }
    | some x =>
      let names := x.ops.map S.showOp
      { subject := r.variant, statement := s!"{r.variant}: no race between concurrent operations"
        level := .refuted, source := "interleaving search"
        scope := some s!"{r.starts} start states, {C.width} operations at once"
        trace := s!"start from {S.showState x.start}" ::
          x.trace.map (fun (k, l) => s!"{opLabel names k}: {l}") ++
          [s!"ends in {S.showState x.final}: {x.kind.text}"]
        fix := v.fix
        headline := atOnce (raceRule x.kind) }
    match v.contract with
    | some k => c.about k
    | none => c

end Evidence
end Tribrach
