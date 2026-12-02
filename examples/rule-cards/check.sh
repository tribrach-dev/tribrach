#!/usr/bin/env sh
# Run by CI after `lake build`: the committed cards must match the model.
set -eu
lake exe cards --check RULES.md
