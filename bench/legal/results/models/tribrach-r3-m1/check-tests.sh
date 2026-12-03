#!/bin/sh
# Runs every tests/*.json and examples/*.json through ./why and compares with "expected_tax".
d="$(cd "$(dirname "$0")" && pwd)"
fail=0
for f in "$d"/examples/*.json "$d"/tests/*.json; do
  want=$(python3 -c "import json,sys; print(json.load(open(sys.argv[1])).get('expected_tax',''))" "$f")
  got=$("$d/why" "$f" 2>&1 | tail -n 1 | sed 's/^= //')
  if [ "$want" = "$got" ]; then echo "ok   $(basename "$f"): $got"; else echo "FAIL $(basename "$f"): expected $want, got $got"; fail=1; fi
done
exit $fail
