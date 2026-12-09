#!/usr/bin/env sh
# Run by CI after `lake build`: the rules as written must conflict (a
# negative example), the fixed rules must not, and both pages must match.
set -eu
lake exe conflicts written --check CONFLICTS.md --expect-conflict
lake exe conflicts fixed --check FIXED.md
# The conflicts as JSON (tribrach.conflicts.v1) for the PR check's "Which
# wins?" card: one pair as written, none once fixed.
lake exe conflicts written --json --expect-conflict > "${TMPDIR:-/tmp}/conflicts-written.json"
lake exe conflicts fixed --json > "${TMPDIR:-/tmp}/conflicts-fixed.json"
python3 - "${TMPDIR:-/tmp}/conflicts-written.json" "${TMPDIR:-/tmp}/conflicts-fixed.json" <<'PY'
import json, sys
w, f = (json.load(open(p)) for p in sys.argv[1:])
assert w["format"] == "tribrach.conflicts.v1" and len(w["conflicts"]) == 1 and not f["conflicts"], (w, f)
assert {w["conflicts"][0]["first"]["name"], w["conflicts"][0]["second"]["name"]} == {"Refund window", "No refunds after settlement"}
PY
# Without --expect-conflict, the written rules fail the build.
if lake exe conflicts written > /dev/null 2>&1; then
  echo "the written rules must fail the conflict check"; exit 1
fi
# The agreed decision's replay vectors are current.
lake exe conflicts vectors | diff -u exported/refunds.vectors.json - \
  || { echo "exported/refunds.vectors.json is stale; fix: lake exe conflicts vectors > exported/refunds.vectors.json"; exit 1; }
# Spec changes need a ticket: the fix names gh:#7 and passes; the same edit
# with no ticket fails (TR0724); a ticket that widens one side of a conflict
# without covering the other fails (TR0727).
lake exe conflicts spec fixed SPEC.fixed.md --base SPEC.md --require-ticket > /dev/null
if lake exe conflicts spec unticketed SPEC.fixed.md --base SPEC.md --require-ticket > /dev/null 2> "${TMPDIR:-/tmp}/tickets.err"; then
  echo "an edit no ticket asked for must fail the ticket gate"; exit 1
fi
grep -q '^TR0724 FR-002 unauthorised' "${TMPDIR:-/tmp}/tickets.err"
if lake exe conflicts spec window SPEC.window.md --base SPEC.md --conflicts "${TMPDIR:-/tmp}/conflicts-written.json" --require-ticket > /dev/null 2> "${TMPDIR:-/tmp}/tickets.err"; then
  echo "a ticket that leaves a conflict uncovered must fail the ticket gate"; exit 1
fi
grep -q '^TR0727 FR-002 incomplete' "${TMPDIR:-/tmp}/tickets.err"

