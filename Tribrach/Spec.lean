import Lean

/-!
# Specs: requirements a rule is written from

A spec is a Markdown file written before the code, such as a feature spec
with numbered requirements and acceptance scenarios. A rule written from
one of its requirements records the requirement's id and a **stamp** of
its text. When someone edits the requirement, the stamp no longer matches,
and the rule has to be read again against the new wording: that is spec
drift, and it is found without a model, a build or a language.

The stamp and the reader are simple enough to copy into any language (the
conformance cases in `tests/conformance/spec.json` pin both down), so a
hook in a coding agent can check drift after every edit while the full
check runs in CI.

## What the reader takes from a spec

- **Requirements**: a list item whose text starts with a bold id, such as
  `- **FR-001**: System MUST …` or `- **SC-002:** …`. An id is capital
  letters and digits in parts joined by `-`, starting with a letter and
  ending with a number (`FR-001`, `SEC-12`, `NFR-API-3`).
- **Acceptance scenarios**: under a heading `User Story N`, a numbered
  item containing `**Given**` gets the id `USN-ASk`, where `k` is the
  item's number as written.

Lines inside fenced code blocks and HTML comments are skipped; so are
items whose text is empty. A requirement or scenario runs on over the lines
that follow it until a blank line, a heading, a fence, a comment, another
requirement or scenario, or a list item that isn't indented: Spec Kit wraps
long requirements, and an edit to a wrapped line is an edit to the
requirement. Indented lines (nested items too) and unindented lines that
aren't list items continue it. Its text is everything after the id (and
its colon), as written, with Markdown left in and each continuation line
trimmed and joined with a space.

## The stamp

`stamp text` is 16 hex digits: FNV-1a (64-bit) over the UTF-8 bytes of the
text with each run of spaces, tabs and line breaks made one space and the
ends trimmed. So re-wrapping or re-indenting a requirement keeps its stamp;
changing a word, a number or punctuation doesn't.
-/

open Lean

namespace Tribrach
namespace Spec

/-- One requirement read from a spec. -/
structure Requirement where
  id : String
  text : String
  deriving Repr, BEq, Inhabited

/-- What a rule records about a requirement it states: its id, and the
stamp of the text the rule was written from.

When the requirement's text was changed on purpose, the entry also says
which work item asked for it (`ticket`, an opaque id such as `gh:#123` or
`jira:ABC-12`; the build never looks it up) and the stamp of the text the
change replaced (`was`). `was` works as compare-and-swap: if the base
branch's text is no longer the one the change was made against, the
change is stale (`Tribrach.Tickets`). Both are empty on an entry that
records no change. -/
structure Ref where
  id : String
  stamp : String
  was : String := ""
  ticket : String := ""
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `req "FR-001" "0123456789abcdef"`, or for a change a work item asked for,
`req "FR-003" "<new stamp>" (was := "<old stamp>") (ticket := "gh:#123")`:
the spelling projects use in Lean, so a hook can find the recorded stamps
without building anything. -/
def req (id stamp : String) (was ticket : String := "") : Ref := { id, stamp, was, ticket }

/-- A requirement declared not a rule (a speed target, a visual), with why,
and the stamp of the text it was declared from. A scope limit ("no preset is
part of this feature") is often one, so editing its text must show as much
as editing a rule's: with a stamp, `check` reports the change. An empty
stamp is an entry written before stamps were recorded; it stays settled. -/
structure NotRule where
  id : String
  why : String
  stamp : String := ""
  /-- As on `Ref`: the stamp a ticketed change replaced. -/
  was : String := ""
  /-- As on `Ref`: the work item that asked for the change. -/
  ticket : String := ""
  deriving Repr, BEq, Inhabited

/-- `("SC-001", "a speed target")`: an unstamped entry, as written before. -/
instance : Coe (String × String) NotRule := ⟨fun (id, why) => { id, why }⟩

/-- `notRule "FR-009" "0123456789abcdef" "a scope limit"`: the spelling
projects use in Lean, so a hook can find the stamp without building. -/
def notRule (id stamp why : String) (was ticket : String := "") : NotRule := { id, why, stamp, was, ticket }

/-- A committed page as `--check` compares it: line endings made `\n`, so a
checkout that turned them into `\r\n` (git's autocrlf on Windows) is still
up to date. -/
def readPage (path : System.FilePath) : IO String :=
  return (← IO.FS.readFile path).replace "\r\n" "\n"

def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Runs of spaces, tabs and line breaks made one space; the ends trimmed. -/
def normalize (s : String) : String :=
  " ".intercalate ((s.splitToList isSpace).filter (· != ""))

def fnv1a64 (b : ByteArray) : UInt64 :=
  b.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

def hex16 (n : UInt64) : String :=
  let digits := (List.range 16).map fun i => ((n >>> (4 * (15 - i).toUInt64)) &&& 15).toNat
  String.ofList (digits.map fun d => "0123456789abcdef".toList[d]!)

/-- The stamp of a requirement's text. -/
def stamp (text : String) : String := hex16 (fnv1a64 (normalize text).toUTF8)

def Requirement.stamp (r : Requirement) : String := Spec.stamp r.text

/-! ## Reading a spec -/

def trimChars (cs : List Char) : List Char :=
  ((cs.dropWhile isSpace).reverse.dropWhile isSpace).reverse

/-- The last part of an id: digits, then optional lower-case letters
(`001`, `010c`, `3ab`). -/
def isNumberPart (p : String) : Bool :=
  let cs := p.toList
  let ds := cs.takeWhile Char.isDigit
  !ds.isEmpty && (cs.drop ds.length).all Char.isLower

/-- `FR-001`, `SC-2`, `NFR-API-3`, `FR-010c`: parts of capitals and digits
joined by `-`, starting with a letter, at least two parts, the last digits
with an optional lower-case suffix. -/
def isId (s : String) : Bool :=
  let parts := s.splitOn "-"
  parts.length ≥ 2 &&
  parts.dropLast.all (fun p => !p.isEmpty && p.toList.all (fun c => c.isUpper || c.isDigit)) &&
  (s.toList.head?.map Char.isUpper).getD false &&
  ((parts.getLast?.map isNumberPart).getD false)

/-- The id and text of a requirement line (already trimmed), if it is one:
`- **ID**: text`, `- **ID:** text` or `* …`. -/
def requirementLine (cs : List Char) : Option (String × String) := do
  let rest ← match cs with
    | '-' :: ' ' :: r => some r
    | '*' :: ' ' :: r => some r
    | _ => none
  let rest := trimChars rest
  let '*' :: '*' :: rest := rest | none
  -- the id runs up to the closing `**`
  let s := String.ofList rest
  let parts := s.splitOn "**"
  let inner :: _ :: _ := parts | none
  let after := String.ofList (rest.drop (inner.length + 2))
  let (id, afterColon) ←
    if inner.endsWith ":" then some (String.ofList (inner.toList.dropLast), after)
    else match (trimChars after.toList) with
      | ':' :: r => some (inner, String.ofList r)
      | _ => none
  if !isId id then none
  let text := String.ofList (trimChars afterColon.toList)
  if text.isEmpty then none
  return (id, text)

/-- The scenario number and text of `k. … **Given** …`, if it is one. -/
def scenarioLine (cs : List Char) : Option (Nat × String) := do
  let digits := cs.takeWhile Char.isDigit
  if digits.isEmpty then none
  let '.' :: ' ' :: rest := cs.drop digits.length | none
  let text := String.ofList (trimChars rest)
  if !((text.splitOn "**Given**").length ≥ 2) then none
  let n ← (String.ofList digits).toNat?
  return (n, text)

/-- The story number of a heading `### User Story N …`, if it is one. -/
def storyHeading (cs : List Char) : Option Nat := do
  let rest := cs.dropWhile (· == '#')
  if rest.length == cs.length then none
  let rest := trimChars rest
  let s := String.ofList rest
  let pre := "User Story "
  if !s.startsWith pre then none
  let digits := (rest.drop pre.length).takeWhile Char.isDigit
  (String.ofList digits).toNat?

def contains (s pat : String) : Bool := (s.splitOn pat).length ≥ 2

/-- Whether a trimmed line starts a list item: `- `, `* `, `+ `, `1. ` or `1) `. -/
def isListStart (cs : List Char) : Bool :=
  match cs with
  | '-' :: ' ' :: _ | '*' :: ' ' :: _ | '+' :: ' ' :: _ => true
  | _ =>
    let d := cs.takeWhile Char.isDigit
    !d.isEmpty && (match cs.drop d.length with
      | '.' :: ' ' :: _ | ')' :: ' ' :: _ => true
      | _ => false)

structure ReadState where
  story : Option Nat := none
  fence : Bool := false
  comment : Bool := false
  /-- The last requirement found may continue on the next line. -/
  cont : Bool := false
  found : Array Requirement := #[]

/-- Every requirement in a spec, in order of appearance. -/
def read (md : String) : List Requirement :=
  let lines := md.splitOn "\n"
  let st := lines.foldl (init := ({} : ReadState)) fun st line =>
    let cs := trimChars line.toList
    let t := String.ofList cs
    let indented := match line.toList with
      | ' ' :: _ | '\t' :: _ => true
      | _ => false
    if st.comment then
      { st with comment := !contains t "-->", cont := false }
    else if t.startsWith "```" || t.startsWith "~~~" then
      { st with fence := !st.fence, cont := false }
    else if st.fence then st
    else if t.startsWith "<!--" then
      { st with comment := !contains t "-->", cont := false }
    else if t.startsWith "#" then
      { st with story := storyHeading cs, cont := false }
    else if t.isEmpty then
      { st with cont := false }
    else match requirementLine cs with
      | some (id, text) => { st with found := st.found.push { id, text }, cont := true }
      | none =>
        match st.story, scenarioLine cs with
        | some n, some (k, text) =>
          { st with found := st.found.push { id := s!"US{n}-AS{k}", text }, cont := true }
        | _, _ =>
          if st.cont && (indented || !isListStart cs) then
            { st with found := st.found.modify (st.found.size - 1) fun r => { r with text := r.text ++ " " ++ t } }
          else { st with cont := false }
  st.found.toList

/-- Ids that appear more than once, each once, in order. -/
def duplicates (rs : List Requirement) : List String :=
  let ids := rs.map (·.id)
  (ids.filter (fun i => ids.count i > 1)).eraseDups

/-- An open question left in the text, such as `[NEEDS CLARIFICATION: …]`. -/
def Requirement.unclear (r : Requirement) : Bool := contains r.text "[NEEDS CLARIFICATION"

/-! ## Checking rules against a spec -/

/-- Where a requirement stands against the rules. -/
inductive Status where
  /-- A rule states it, written from the current text. -/
  | current
  /-- Rules state it, but were written from other text (their stamps). -/
  | drifted (was : List String)
  /-- No rule states it, and it isn't declared as not a rule. -/
  | uncovered
  /-- The text still has an open question. -/
  | unclear
  /-- Declared as not a rule (a speed target, a visual), with why. -/
  | notRule (why : String)
  /-- Declared not a rule from another text: someone must say whether it
  still isn't one. -/
  | notRuleChanged (why : String) (was : String)
  deriving Repr, BEq

def Status.name : Status → String
  | .current => "current" | .drifted _ => "drifted" | .uncovered => "uncovered"
  | .unclear => "unclear" | .notRule _ => "not-a-rule" | .notRuleChanged _ _ => "not-a-rule-changed"

/-- Whether the status lets a change through `--require-current`. -/
def Status.ok : Status → Bool
  | .current | .notRule _ => true
  | _ => false

structure Line where
  req : Requirement
  status : Status
  /-- The rules that state the requirement, by name. -/
  rules : List String
  deriving Repr

/-- A rule that states a requirement the spec doesn't have. -/
structure Orphan where
  rule : String
  id : String
  deriving Repr, BEq

structure Check where
  lines : List Line
  orphans : List Orphan
  duplicates : List String
  deriving Repr

def Check.ok (c : Check) : Bool :=
  c.lines.all (·.status.ok) && c.orphans.isEmpty && c.duplicates.isEmpty

/-- Each requirement's status, given every rule's name and the refs it
records, and the ids declared as not rules. An open question wins over
everything but "not a rule"; then drift (any stating rule with another
stamp); then current; else uncovered. -/
def check (reqs : List Requirement) (rules : List (String × List Ref))
    (notRules : List NotRule := []) : Check :=
  let lines := reqs.map fun r =>
    let stating := rules.filter (fun (_, refs) => refs.any (·.id == r.id))
    let names := stating.map (·.1)
    let stale := (stating.flatMap (·.2)).filter (fun x => x.id == r.id && x.stamp != r.stamp)
    let status := match notRules.find? (·.id == r.id) with
      | some n => if n.stamp.isEmpty || n.stamp == r.stamp then .notRule n.why else .notRuleChanged n.why n.stamp
      | none =>
        if r.unclear then .unclear
        else if !stale.isEmpty then .drifted (stale.map (·.stamp)).eraseDups
        else if !stating.isEmpty then .current
        else .uncovered
    { req := r, status, rules := names }
  let orphans := rules.flatMap fun (name, refs) =>
    (refs.filter (fun x => !reqs.any (·.id == x.id))).map fun x => { rule := name, id := x.id }
  { lines, orphans, duplicates := duplicates reqs }

/-- What to do about a status, in plain words. -/
def Status.fix (id : String) (stampNow : String) : Status → String
  | .current => ""
  | .drifted _ => s!"The requirement changed since its rule was written. Read it again, change the rule (and its proofs) if it now says something else, then record `req \"{id}\" \"{stampNow}\"` on the rule."
  | .uncovered => s!"Write a rule for it with `req \"{id}\" \"{stampNow}\"`, or declare it not a rule (with why) if it can't be one, such as a speed target."
  | .unclear => "Answer the open question in the spec first; a rule can't be written from a requirement that is still being decided."
  | .notRule _ => ""
  | .notRuleChanged why _ => s!"The requirement is declared not a rule ({why}) and changed since. Say whether that still holds: if so, record `notRule \"{id}\" \"{stampNow}\" \"…\"`; if it now describes behaviour, write a rule for it; if the edit was a mistake, revert it."

def lineJson (l : Line) : Json :=
  Json.mkObj ([("id", Json.str l.req.id), ("text", Json.str l.req.text), ("stamp", Json.str l.req.stamp),
    ("status", Json.str l.status.name), ("rules", Json.arr (l.rules.map Json.str).toArray)] ++
    (match l.status with
     | .drifted was => [("was", Json.arr (was.map Json.str).toArray)]
     | .notRule why => [("why", Json.str why)]
     | .notRuleChanged why was => [("why", Json.str why), ("was", Json.arr #[Json.str was])]
     | _ => []))

/-- The check as `tribrach.spec-check.v1`. -/
def Check.json (c : Check) (spec : String) : Json :=
  Json.mkObj [("format", "tribrach.spec-check.v1"), ("spec", Json.str spec), ("ok", Json.bool c.ok),
    ("requirements", Json.arr (c.lines.map lineJson).toArray),
    ("orphans", Json.arr (c.orphans.map fun o => Json.mkObj [("rule", Json.str o.rule), ("id", Json.str o.id)]).toArray),
    ("duplicates", Json.arr (c.duplicates.map Json.str).toArray)]

/-! ## Pinned examples -/

#guard stamp "System MUST  reject\n  a tag-less URL." == stamp "System MUST reject a tag-less URL."
#guard stamp "a" != stamp "b"
#guard stamp "" == "cbf29ce484222325"
#guard isId "FR-001" && isId "NFR-API-3" && isId "FR-010c" && isId "FR-1ab" && !isId "FR" && !isId "fr-1"
  && !isId "FR-1A" && !isId "FR-a" && !isId "FR-1a2" && !isId "FR-1a-2" && !isId "1-FR" && !isId "FR--1"
#guard (read "- **FR-001**: System MUST pin tags.\n- **SC-1:** Fast.").map (·.id) == ["FR-001", "SC-1"]
#guard (read "### User Story 2 - Install (Priority: P1)\n\n1. **Given** a, **When** b, **Then** c\n2. Not a scenario").map (·.id) == ["US2-AS1"]
#guard (read "<!--\n- **FR-009**: hidden\n-->\n```\n- **FR-008**: code\n```\n- **FR-001**: shown").map (·.id) == ["FR-001"]
#guard (check (read "- **FR-001**: a\n- **FR-002**: b") [("R", [req "FR-001" (stamp "a"), req "FR-003" "x"])]).orphans == [{ rule := "R", id := "FR-003" }]
#guard ((check (read "- **FR-009**: No preset.") [] [notRule "FR-009" (stamp "No preset.") "scope"]).lines.map (·.status)) == [.notRule "scope"]
#guard ((check (read "- **FR-009**: A preset.") [] [notRule "FR-009" (stamp "No preset.") "scope"]).lines.map (·.status)) == [.notRuleChanged "scope" (stamp "No preset.")]
#guard ((check (read "- **FR-009**: A preset.") [] [("FR-009", "scope")]).lines.map (·.status)) == [.notRule "scope"]

end Spec
end Tribrach
