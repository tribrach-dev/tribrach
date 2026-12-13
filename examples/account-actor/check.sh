#!/usr/bin/env sh
# Run by CI after `lake build`: the committed cards and report must match.
set -eu
lake exe cards --check RULES.md
lake exe report --check REPORT.md
lake exe triage reports.json
lake exe triage --shipped shipped.json
