#!/bin/bash
# runs every example and compares the final "= N" line with "expected"
cd "$(dirname "$0")"
fail=0
for f in examples/*.json; do
  exp=$(python3 -c "import json,sys;print(json.load(open('$f'))['expected'])")
  got=$(python3 tax.py "$f" | tail -1 | sed 's/^= //')
  if [ "$exp" == "$got" ]; then echo "PASS $f ($got)"; else echo "FAIL $f expected $exp got $got"; fail=1; fi
done
exit $fail
