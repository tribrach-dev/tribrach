#!/bin/sh
# Runs every example (examples/expected.txt = the four training cases) and every regression
# case (tests/expected.txt, expected values worked out by hand from the statutes).
d="$(cd "$(dirname "$0")" && pwd)"
cd "$d" || exit 2
./why examples/case1.json >/dev/null 2>&1   # build once
fail=0
for dir in examples tests; do
  while read -r name want; do
    got="$(./why "$dir/$name.json" 2>&1 | tail -n 1 | sed 's/^= //')"
    if [ "$got" = "$want" ]; then echo "ok    $dir/$name = $got"; else echo "FAIL  $dir/$name: got '$got', want $want"; fail=1; fi
  done < "$dir/expected.txt"
done
exit $fail
