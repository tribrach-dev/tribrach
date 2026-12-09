#!/usr/bin/env sh
# Run by CI after `lake build`. The client inherits specpack-http's rules
# and declares its one override: cards, spec check and pack check pass.
# Each negative case must stay red with its code.
set -eu
lake exe retry cards --check CARDS.md
lake exe retry cards --spec SPEC.md --check SPEC-CHECK.md
lake exe retry cards --spec SPEC.md --require-current > /dev/null
lake exe retry pack client > /dev/null
lake exe retry pack widened-ticketed > /dev/null
expect() {
  case="$1"; code="$2"
  if lake exe retry pack "$case" > /dev/null 2> "${TMPDIR:-/tmp}/pack.err"; then
    echo "pack case $case must fail with $code"; exit 1
  fi
  grep -q "^$code " "${TMPDIR:-/tmp}/pack.err" || { echo "pack case $case: expected $code, got:"; cat "${TMPDIR:-/tmp}/pack.err"; exit 1; }
}
expect undeclared TR1101
expect widened TR1103
expect too-many TR1106
