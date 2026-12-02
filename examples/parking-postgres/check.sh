#!/usr/bin/env sh
# Run by CI after `lake build`: the exported tables and the report must match.
set -eu
lake exe export --check
lake exe export-recovery --check
lake exe report --check REPORT.md
# The host manifest and vectors the build wrote match the committed ones.
python3 - <<'PY'
import json, subprocess, sys
stale = []
for name in ("parking.manifest.json", "parking.vectors.json", "tribrach.graph.json"):
    path = "exported/" + name
    committed = subprocess.run(["git", "show", "HEAD:examples/parking-postgres/" + path], capture_output=True, text=True)
    if committed.returncode != 0 or json.loads(committed.stdout) != json.load(open(path)):
        stale.append(path)
for p in stale:
    print(f"FAIL {p} is stale: commit what `lake build` wrote")
r = json.load(open("exported/tribrach.refresh.json"))
if r["items"] or r["changed"]:
    print("FAIL exported/tribrach.refresh.json lists links to re-check:", json.dumps(r))
    stale.append("refresh")
sys.exit(1 if stale else 0)
PY
echo "exported host manifest and vectors are up to date"
