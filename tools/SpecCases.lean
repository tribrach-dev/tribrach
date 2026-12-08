import Tribrach.Spec
import Tribrach.Schema

/-!
Writes and checks `tests/conformance/spec.json`: how a tool outside Lean
reads a spec's requirements, stamps their text and checks the stamps rules
recorded (`Tribrach.Spec`). A coding-agent hook that checks drift after
every edit must give exactly these results.

* `lake env lean --run tools/SpecCases.lean` checks the committed file;
* `lake env lean --run tools/SpecCases.lean write` rewrites it.
-/

open Lean Tribrach Spec

def stampCases : List String := [
  "", "System MUST reject a tag-less URL.", "  System MUST\treject a\n  tag-less URL.  ",
  "System MUST reject a tag-less URL", "Prix: 12 €, délai ≤ 2 s", "a\r\nb"]

def specCases : List (String × String) := [
  ("requirements", "# Feature\n\n## Requirements\n\n- **FR-001**: System MUST pin each download to a tag.\n* **FR-002:** System MUST verify the checksum before trusting an archive.\n- **SC-001**: Installs finish in under 10 s.\n- **NFR-API-3**: Responses carry a version.\n- **FR-002a**: System MUST verify the size too.\n"),
  ("not-requirements", "- **fr-001**: lower case\n- **FR**: no number\n- **FR-1A**: a capital at the end\n- **FR-1a2**: digits after the letters\n- **FR-004**:\n- FR-005: not bold\n- **Note**: a bold word\n1. **FR-006**: numbered, not a list item\n"),
  ("scenarios", "### User Story 1 - Install (Priority: P1)\n\n**Acceptance Scenarios**:\n\n1. **Given** a pinned URL, **When** installing, **Then** it downloads.\n2. **Given** a floating URL, **When** installing, **Then** it refuses.\n3. Not a scenario: no Given.\n\n### Edge Cases\n\n1. **Given** this is outside a story, **When** read, **Then** it is skipped.\n\n### User Story 12 - Update\n\n4. **Given** numbering starts at 4, **When** read, **Then** the id keeps 4.\n"),
  ("skipped", "<!--\n- **FR-009**: in a comment\n-->\n<!-- one line --> \n```markdown\n- **FR-008**: in a fence\n```\n- **FR-001**: outside both\n"),
  ("duplicates", "- **FR-001**: first\n- **FR-002**: second\n- **FR-001**: again\n"),
  ("unclear", "- **FR-001**: System MUST keep logs for [NEEDS CLARIFICATION: how long?].\n"),
  ("wrapped", "## Requirements\n\n- **FR-001**: System MUST refuse an archive whose checksum\n  does not match the catalogue's, and say which one.\n- **FR-002**: System MUST log each refusal\nwith the entry's id.\n  - including the URL it tried\n- Not a requirement.\n- **FR-003**: Ends at a blank line.\n\nA paragraph after it.\n- **FR-004**: Ends at the next item.\n- **FR-005**: Keeps [NEEDS CLARIFICATION:\n  how long?] open across lines.\n\n### User Story 1 - Wrapped scenarios\n\n1. **Given** a pinned URL, **When** installing,\n   **Then** it downloads.\n2. **Given** a floating URL, **Then** it refuses.\n")]

def reqJson (r : Requirement) : Json :=
  Json.mkObj [("id", Json.str r.id), ("text", Json.str r.text), ("stamp", Json.str r.stamp), ("unclear", Json.bool r.unclear)]

def checkSpec : String :=
  "- **FR-001**: Pin each download to a tag.\n- **FR-002**: Verify the checksum before trusting an archive.\n- **FR-003**: Refuse an archive whose provenance can't be read.\n- **FR-004**: Keep logs for [NEEDS CLARIFICATION: how long?].\n- **SC-001**: Installs finish in under 10 s.\n- **FR-005**: Show the archive's size.\n"

def checkCases : List (String × List (String × List Ref) × List NotRule) := [
  ("one-open-question", [("Pinned", [req "FR-001" (stamp "Pin each download to a tag.")]),
    ("Checksum first", [req "FR-002" (stamp "Verify the checksum before trusting an archive."),
      req "FR-003" (stamp "Refuse an archive whose provenance can't be read.")])],
    [("SC-001", "a speed target"), ("FR-005", "a display detail")]),
  ("not-a-rule-stamped", [("Pinned", [req "FR-001" (stamp "Pin each download to a tag.")])],
    [notRule "SC-001" (stamp "Installs finish in under 10 s.") "a speed target",
     notRule "FR-005" (stamp "Show the archive's size and name.") "a display detail"]),
  ("drifted-uncovered-orphan", [("Pinned", [req "FR-001" "0000000000000000"]),
    ("Checksum first", [req "FR-002" (stamp "Verify the checksum before trusting an archive.")]),
    ("Old rule", [req "FR-009" "0123456789abcdef"])], [("SC-001", "a speed target")]),
  ("two-rules-one-stale", [("Pinned", [req "FR-001" (stamp "Pin each download to a tag.")]),
    ("Pinned, older", [req "FR-001" "1111111111111111"])], [])]

def file : Json := Json.mkObj [
  ("description", "How a tool outside Lean reads requirements from a spec, stamps their text and checks the stamps rules and not-a-rule entries record (Tribrach.Spec). stamps: text -> stamp (FNV-1a 64 over the UTF-8 of the text with whitespace runs made one space and the ends trimmed, as 16 hex digits). specs: Markdown -> requirements in order (id, text, stamp, unclear) and ids used twice. checks: the requirements of `spec`, each rule's refs and the ids declared not rules (with the stamp of the text each was declared from; none = settled whatever the text, as before stamps) -> tribrach.spec-check.v1 (schema/spec-check.schema.json). Written by tools/SpecCases.lean."),
  ("stamps", Json.arr (stampCases.map fun t => Json.mkObj [("text", Json.str t), ("stamp", Json.str (stamp t))]).toArray),
  ("specs", Json.arr (specCases.map fun (id, md) =>
    let rs := read md
    Json.mkObj [("id", Json.str id), ("markdown", Json.str md),
      ("requirements", Json.arr (rs.map reqJson).toArray),
      ("duplicates", Json.arr ((duplicates rs).map Json.str).toArray)]).toArray),
  ("spec", Json.str checkSpec),
  ("checks", Json.arr (checkCases.map fun (id, rules, notRules) =>
    Json.mkObj [("id", Json.str id),
      ("rules", Json.arr (rules.map fun (n, refs) => Json.mkObj [("rule", Json.str n),
        ("requirements", Json.arr (refs.map fun x => Json.mkObj [("id", Json.str x.id), ("stamp", Json.str x.stamp)]).toArray)]).toArray),
      ("notRules", Json.arr (notRules.map fun n => Json.mkObj ([("id", Json.str n.id), ("why", Json.str n.why)] ++
        (if n.stamp.isEmpty then [] else [("stamp", Json.str n.stamp)]))).toArray),
      ("expect", (check (read checkSpec) rules notRules).json "spec.md")]).toArray)]

def order : List String :=
  ["description", "stamps", "specs", "spec", "checks", "id", "text", "markdown", "rule", "notRules", "why",
   "format", "ok", "requirements", "orphans", "duplicates", "stamp", "status", "unclear", "rules", "was", "expect"]

def path : System.FilePath := "tests/conformance/spec.json"

def main (args : List String) : IO UInt32 := do
  let text := Schema.renderJson file order ++ "\n"
  if args == ["write"] then
    IO.FS.writeFile path text
    IO.println s!"wrote {path}: {stampCases.length} stamps, {specCases.length} specs, {checkCases.length} checks"
    return 0
  let current ← IO.FS.readFile path
  if current == text then
    IO.println s!"ok   {path} matches Tribrach.Spec"
    return 0
  IO.eprintln s!"{path} is out of date; run `lake env lean --run tools/SpecCases.lean write`"
  return 1
