#!/bin/sh
# Runs examples/ex*.json and compares with the "tax" in ../train.json (same order).
cd "$(dirname "$0")"
ok=1
for i in 1 2 3 4; do
  got=$(python3 -I tax.py examples/ex$i.json | tail -1 | sed 's/^= //')
  want=$(python3 -c "import json;print(json.load(open('../train.json'))[$i-1]['tax'])")
  if [ "$got" = "$want" ]; then echo "ex$i OK ($got)"; else echo "ex$i FAIL got $got want $want"; ok=0; fi
done
[ $ok = 1 ]
