#!/usr/bin/env sh
# Run by CI after `lake build`: the rules as written must conflict (a
# negative example), the fixed rules must not, and both pages must match.
set -eu
lake exe conflicts written --check CONFLICTS.md --expect-conflict
lake exe conflicts fixed --check FIXED.md
# Without --expect-conflict, the written rules fail the build.
if lake exe conflicts written > /dev/null 2>&1; then
  echo "the written rules must fail the conflict check"; exit 1
fi
# The agreed decision's replay vectors are current.
lake exe conflicts vectors | diff -u exported/refunds.vectors.json - \
  || { echo "exported/refunds.vectors.json is stale; fix: lake exe conflicts vectors > exported/refunds.vectors.json"; exit 1; }
