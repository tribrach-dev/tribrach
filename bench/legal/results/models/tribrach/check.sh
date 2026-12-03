#!/bin/sh
# Runs every example in examples/ and compares the result with its "expected_tax".
d="$(cd "$(dirname "$0")" && pwd)"
status=0
for f in "$d"/examples/*.json "$d"/examples/more/*.json; do
  want=$(grep -o '"expected_tax": *[0-9-]*' "$f" | grep -o '[0-9-]*$')
  got=$("$d/why" "$f" 2>&1 | tail -n 1 | sed 's/^= //')
  if [ "$got" = "$want" ]; then echo "ok    $(basename "$f"): $got"
  else echo "FAIL  $(basename "$f"): got $got, expected $want"; status=1; fi
done
exit $status
