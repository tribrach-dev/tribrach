#!/bin/sh
# Runs the actions' scripts on fixtures (CI calls it after building
# examples/feedback-triage and examples/payment-retry). Positive and
# expected-fail cases:
#  - an issue with a duplicate-id report triages as a bug, with its labels;
#  - an issue whose report isn't JSON triages as need-info (malformed);
#  - an issue with no report is skipped;
#  - a double charge in a ```json block is a bug that reproduces at once,
#    with the race's steps, its fix and the rule it breaks; rules from
#    another project don't match;
#  - a diff where a claim got weaker annotates an error, a revision a notice;
#  - on a merge, the claim's level on each side alone, and which side
#    brought the rule; a side that breaks it alone is named; the sides are
#    the pull request's own merge parents, not GitHub's synthetic merge;
#  - regression-watch opens, updates and closes issues, and spots a fixed
#    bug that is back;
#  - pr-check's thread layout: a lead with the decision, one comment per
#    rule involved (an edited requirement as a diff, its evidence once),
#    the full cards left to the job summary; no comment when nothing needs
#    a look, one short one when evidence only got stronger;
#  - pr-check's comment bundle (tribrach.pr-comment.v1) is written with
#    the artifact name for its key; a bad head commit or key is refused;
#  - `/tribrach` commands answer from the bot's own data block; a forged
#    block, a bot's comment, an unknown command and plain text get no answer
#    from the data; --bot takes a comma-separated list of trusted posters.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
fixture="$root/examples/feedback-sources/fixtures/issue-event.json"
triage() { (cd "$root/examples/feedback-triage" && lake exe triage --json "$1/reports.json") > "$1/triage.jsonl"; }
expect() { if [ "$1" = "$2" ]; then echo "ok   $3"; else echo "FAIL $3: got '$1', want '$2'"; exit 1; fi; }

python3 "$root/actions/issue-triage/issue.py" pull "$fixture" "$tmp/bug" > /dev/null
triage "$tmp/bug"
python3 "$root/actions/issue-triage/issue.py" digest "$tmp/bug" > /dev/null
expect "$(cat "$tmp/bug/outcome")" bug "a duplicate-id report is a bug"
expect "$(head -1 "$tmp/bug/labels")" triage:bug "its first label"
has() { if grep -q "$1" "$2"; then echo "ok   $3"; else echo "FAIL $3"; exit 1; fi; }
has 'Replay (test case)' "$tmp/bug/digest.md" "its digest carries the replay"

python3 - "$fixture" "$tmp" <<'PY'
import json, sys
e = json.load(open(sys.argv[1]))
e["issue"]["body"] = "### What happened?\n\nbroken\n\n```tribrach-report\n{not json\n```\n"
json.dump(e, open(sys.argv[2] + "/bad.json", "w"))
e["issue"]["body"] = "No report here."
json.dump(e, open(sys.argv[2] + "/none.json", "w"))
PY
python3 "$root/actions/issue-triage/issue.py" pull "$tmp/bad.json" "$tmp/bad" --model todo.v1 > /dev/null
triage "$tmp/bad"
python3 "$root/actions/issue-triage/issue.py" digest "$tmp/bad" > /dev/null
expect "$(cat "$tmp/bad/outcome")" need-info "a report that isn't JSON needs info"
has "isn't valid JSON (line 1" "$tmp/bad/digest.md" "its digest says where the JSON breaks"
python3 "$root/actions/issue-triage/issue.py" pull "$tmp/none.json" "$tmp/none" > /dev/null
expect "$(cat "$tmp/none/reports.json")" "[]" "an issue with no report is skipped"

# A race: payment-retry's double charge, attached as a plain ```json block.
python3 - "$fixture" "$tmp" <<'PY2'
import json, sys
e = json.load(open(sys.argv[1]))
report = {"model": "payment-retry.v1", "start": {"charges": 0},
          "ops": [{"op": "charge"}, {"op": "charge"}], "observed": {"charges": 2}}
e["issue"]["body"] = "### What happened?\n\nCharged twice.\n\n```json\n" + json.dumps(report) + "\n```\n"
json.dump(e, open(sys.argv[2] + "/race.json", "w"))
PY2
python3 "$root/actions/issue-triage/issue.py" pull "$tmp/race.json" "$tmp/race" > /dev/null
(cd "$root/examples/payment-retry" && lake exe triage --json "$tmp/race/reports.json") > "$tmp/race/triage.jsonl"
(cd "$root/examples/payment-retry" && lake exe report --json) > "$tmp/race/evidence.json"
python3 "$root/actions/issue-triage/issue.py" digest "$tmp/race" --evidence "$tmp/race/evidence.json" > /dev/null
expect "$(cat "$tmp/race/outcome")" bug "a double charge in a json block is a bug"
has "Reproduces when run at once" "$tmp/race/digest.md" "its digest shows the race"
has "second .charge.: finds none" "$tmp/race/digest.md" "with the race's steps"
has "unique index" "$tmp/race/digest.md" "and the fix"
has "at once): Check then insert is refuted" "$tmp/race/digest.md" "and the rule it breaks, refuted for the design that races"
python3 "$root/actions/issue-triage/issue.py" digest "$tmp/bug" --evidence "$tmp/race/evidence.json" > /dev/null
if grep -q "Rules this breaks" "$tmp/bug/digest.md"; then echo "FAIL another model's rules matched"; exit 1; fi
echo "ok   rules from another project's report don't match"

cat > "$tmp/diff.json" <<'JSON'
{"format": "tribrach.evidence-diff.v1", "entries": [
  {"key": "Races/booking", "changes": ["weaker"], "head": {"level": "tested", "statement": "no double booking"}},
  {"key": "Rules/refund", "changes": ["revised"], "head": {"level": "proved", "statement": "refund window"}},
  {"key": "Rules/same", "changes": []}]}
JSON
out=$(python3 "$root/actions/pr-check/annotate.py" "$tmp/diff.json" weaker,refuted)
expect "$(echo "$out" | grep -c '^::error')" 1 "a weaker claim annotates an error"
expect "$(echo "$out" | grep -c '^::notice')" 1 "a revised claim annotates a notice"
# A merge: the rule arrives on one side, the other side passes alone, and
# together the rule is refuted.
claim() { printf '{"sections": [{"name": "Running at the same time", "claims": [{"subject": "Locked", "contract": "bank.transfer", "statement": "Locked: no race", "headline": "Balances stay non-negative.", "level": "%s"}]}]}' "$1"; }
echo '{"sections": []}' > "$tmp/base.json"
claim checked > "$tmp/rule.json"
echo '{"sections": []}' > "$tmp/ops.json"
claim refuted > "$tmp/both.json"
echo '{"entries": [{"key": "contract:bank.transfer", "changes": ["refuted"]}]}' > "$tmp/mdiff.json"
python3 "$root/actions/pr-check/sides.py" "$tmp/mdiff.json" "$tmp/base.json" "$tmp/both.json" weaker,refuted \
  "#22=$tmp/rule.json" "#28=$tmp/ops.json" > "$tmp/sides.md"
has "| Balances stay non-negative | absent | checked | absent | refuted |" "$tmp/sides.md" "a merge shows the claim on each side"
has "The rule came from #22; #28 changes what it runs against" "$tmp/sides.md" "and says which side brought what"
if grep -q '\.:' "$tmp/sides.md"; then echo "FAIL a claim's full stop reads .:"; exit 1; fi
echo "ok   a claim ending in a full stop reads cleanly"
claim refuted > "$tmp/ops.json"
python3 "$root/actions/pr-check/sides.py" "$tmp/mdiff.json" "$tmp/base.json" "$tmp/both.json" weaker,refuted \
  "#22=$tmp/rule.json" "#28=$tmp/ops.json" > "$tmp/sides.md"
has "Already refuted on #28 alone" "$tmp/sides.md" "a side that breaks it alone is named"
python3 "$root/actions/pr-check/sides.py" "$tmp/mdiff.json" "$tmp/base.json" "$tmp/both.json" revised \
  "#22=$tmp/rule.json" > "$tmp/sides.md"
expect "$(cat "$tmp/sides.md")" "" "nothing named in fail-on, no section"
# Which merge: the pull request's own merge commit, not GitHub's synthetic
# merge of the pull request into a base that moved on.
g() { git -C "$tmp/repo" -c user.name=t -c user.email=t@example.com "$@"; }
mkdir "$tmp/repo" && g init -q -b main && g commit -q --allow-empty -m base
base=$(g rev-parse HEAD)
g checkout -q -b rule && g commit -q --allow-empty -m "add the rule" && rule=$(g rev-parse HEAD)
g checkout -q -b ops "$base" && g commit -q --allow-empty -m "add an operation" && ops=$(g rev-parse HEAD)
g checkout -q rule && g merge -q --no-ff ops -m "Merge ops into rule" && head=$(g rev-parse HEAD)
g checkout -q main && g commit -q --allow-empty -m "main moves on" && g merge -q --no-ff "$head" -m synthetic
parents=$(cd "$tmp/repo" && sh "$root/actions/pr-check/merge-parents.sh" "$base" "$head" | paste -sd' ' -)
expect "$parents" "$rule $ops" "the sides are the pull request's own merge parents"
parents=$(cd "$tmp/repo" && sh "$root/actions/pr-check/merge-parents.sh" "$base" "$rule")
expect "$parents" "" "a pull request with no merge commit has no sides"
# The base merged into the branch to catch up, then more commits: the base
# is not a side, so there is no table (a fast-forward pull request).
(cd "$tmp/repo" && g checkout -q -b catchup "$rule" && g merge -q --no-ff main -m "Merge main" && g commit -q --allow-empty -m "after the merge")
cbase=$(cd "$tmp/repo" && git rev-parse main) chead=$(cd "$tmp/repo" && git rev-parse catchup)
parents=$(cd "$tmp/repo" && sh "$root/actions/pr-check/merge-parents.sh" "$cbase" "$chead")
expect "$parents" "" "merging the base into the branch brings no sides"
# Regression watch: a claim weaker than the baseline opens one issue with its
# trace and fix; the same claim on the next run updates that issue; back at
# the baseline it is closed; a closed bug report that no longer gets its
# verdict opens a "fixed bug is back" issue.
rw="$root/actions/regression-watch/regress.py"
(cd "$root/examples/payment-retry" && lake exe report --json) > "$tmp/rw-base.json"
python3 - "$tmp" <<'PY2'
import json, sys
d = json.load(open(sys.argv[1] + "/rw-base.json"))
for sec in d["sections"]:
    for c in sec["claims"]:
        if c.get("subject") == "Unique key":
            c["level"] = "refuted"
            c["trace"] = ["first `charge`: claims the key", "second `charge`: claims the key"]
            c["fix"] = "Claim the key before charging."
json.dump(d, open(sys.argv[1] + "/rw-head.json", "w"))
PY2
(cd "$root/examples/payment-retry" && lake exe report diff "$tmp/rw-base.json" "$tmp/rw-head.json" --json) > "$tmp/rw-diff.json" || true
echo '[]' > "$tmp/rw-open.json"
python3 "$rw" plan "$tmp/rw-diff.json" "$tmp/rw-head.json" "$tmp/rw-open.json" --baseline evidence/release.json > "$tmp/rw-plan.json"
expect "$(python3 -c 'import json,sys; p=json.load(open(sys.argv[1])); print(len(p["open"]), len(p["update"]), len(p["close"]))' "$tmp/rw-plan.json")" "1 0 0" "a refuted claim opens one issue"
expect "$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["open"][0]["title"])' "$tmp/rw-plan.json")" "Regression: One key is charged at most once (when operations run at once) is refuted since evidence/release.json" "titled by the claim's headline and the baseline"
python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["open"][0]["body"])' "$tmp/rw-plan.json" > "$tmp/rw-body.md"
has "was checked in .evidence/release.json. and is refuted now" "$tmp/rw-body.md" "it says what changed"
has "Claim the key before charging" "$tmp/rw-body.md" "with the fix"
has "tribrach-regression:" "$tmp/rw-body.md" "and a marker to find it again"
python3 -c 'import json,sys; b=json.load(open(sys.argv[1]))["open"][0]["body"]; print(json.dumps([{"number": 7, "body": b}, {"number": 9, "body": "a person'"'"'s issue"}]))' "$tmp/rw-plan.json" > "$tmp/rw-open.json"
python3 "$rw" plan "$tmp/rw-diff.json" "$tmp/rw-head.json" "$tmp/rw-open.json" > "$tmp/rw-plan.json"
expect "$(python3 -c 'import json,sys; p=json.load(open(sys.argv[1])); print(len(p["open"]), [u["number"] for u in p["update"]], len(p["close"]))' "$tmp/rw-plan.json")" "0 [7] 0" "the next run updates the same issue"
(cd "$root/examples/payment-retry" && lake exe report diff "$tmp/rw-base.json" "$tmp/rw-base.json" --json) > "$tmp/rw-same.json" || true
python3 "$rw" plan "$tmp/rw-same.json" "$tmp/rw-base.json" "$tmp/rw-open.json" > "$tmp/rw-plan.json"
expect "$(python3 -c 'import json,sys; p=json.load(open(sys.argv[1])); print(len(p["open"]), len(p["update"]), [c["number"] for c in p["close"]])' "$tmp/rw-plan.json")" "0 0 [7]" "back at the baseline it is closed, and a person's issue is left alone"
(cd "$root/examples/payment-retry" && lake exe triage --json reports.json) > "$tmp/rw-triage.jsonl" 2> /dev/null || true
echo '[]' > "$tmp/rw-open.json"
python3 "$rw" plan "$tmp/rw-same.json" "$tmp/rw-base.json" "$tmp/rw-open.json" --reports "$root/examples/payment-retry/reports.json" --triage "$tmp/rw-triage.jsonl" > "$tmp/rw-plan.json"
expect "$(python3 -c 'import json,sys; print(len(json.load(open(sys.argv[1]))["open"]))' "$tmp/rw-plan.json")" "0" "reports that keep their verdicts open nothing"
sed 's/"verdict":"code-bug"/"verdict":"cannot-reproduce"/' "$tmp/rw-triage.jsonl" > "$tmp/rw-triage-back.jsonl"
python3 "$rw" plan "$tmp/rw-same.json" "$tmp/rw-base.json" "$tmp/rw-open.json" --reports "$root/examples/payment-retry/reports.json" --triage "$tmp/rw-triage-back.jsonl" > "$tmp/rw-plan.json"
expect "$(python3 -c 'import json,sys; print([o["title"] for o in json.load(open(sys.argv[1]))["open"]])' "$tmp/rw-plan.json")" "['Regression: fixed bug charged-twice is back']" "a report that loses its verdict opens a fixed-bug-is-back issue"
python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["open"][0]["body"])' "$tmp/rw-plan.json" > "$tmp/rw-back.md"
expect "$(python3 - "$tmp/rw-back.md" <<'PY2'
import re, sys
line = next(l for l in open(sys.argv[1]) if "Triage says:" in l)
print(bool(re.search(r"as `cannot-reproduce`\. Triage says: .+[.!?]$", line.strip())))
PY2
)" True "the triage reason is its own sentence"

# Conversation: `/tribrach` commands answered from the data block the checks
# leave in their comments, and only from the bot's own comments.
cv="$root/actions/converse/converse.py"
data=$(python3 "$cv" pack pr "$tmp/rw-diff.json" "$tmp/rw-head.json")
echo "$data" > "$tmp/cv-block.md"
has "Ask me in a comment" "$tmp/cv-block.md" "the check's comment says how to ask"
ask() { # ask COMMAND AUTHOR [COMMENTER_TYPE]
  python3 - "$tmp" "$1" "$2" "${3:-User}" "$data" <<'PY2'
import json, sys
tmp, text, author, kind, data = sys.argv[1:]
json.dump({"issue": {"number": 5, "pull_request": {}}, "comment": {"body": text, "user": {"login": "visitor", "type": kind}}},
          open(tmp + "/cv-event.json", "w"))
json.dump([{"user": {"login": author}, "body": "## Tribrach evidence check\n\n" + data}], open(tmp + "/cv-comments.json", "w"))
PY2
  python3 "$cv" answer "$tmp/cv-event.json" "$tmp/cv-comments.json" > "$tmp/cv-reply.md"
}
ask "Thanks! /tribrach why" "github-actions[bot]"
has "is refuted here" "$tmp/cv-reply.md" "/tribrach why says what changed"
has "first .charge.: claims the key" "$tmp/cv-reply.md" "with the shortest way it breaks"
has "Ask me in a comment: ./tribrach why." "$tmp/cv-reply.md" "and reminds which commands there are"
ask "/tribrach fix" "github-actions[bot]"
has "Claim the key before charging" "$tmp/cv-reply.md" "/tribrach fix gives the fix"
ask "/tribrach rules" "github-actions[bot]"
has "| Unique key | refuted | yes |" "$tmp/cv-reply.md" "/tribrach rules lists rules weakest first, marking what changed"
ask "/tribrach why 9" "github-actions[bot]"
has "There is no rule 9" "$tmp/cv-reply.md" "a rule number out of range says so"
ask "/tribrach deploy; rm -rf /" "github-actions[bot]"
has "I don't know that command" "$tmp/cv-reply.md" "an unknown command gets the help"
if grep -q "deploy\|rm -rf" "$tmp/cv-reply.md"; then echo "FAIL the comment's own text was echoed"; exit 1; fi
echo "ok   and the comment's own text is never echoed"
ask "/tribrach why" "mallory"
has "No Tribrach check has run" "$tmp/cv-reply.md" "a data block in someone else's comment is ignored"
ask "/tribrach why" "tribrach-verification[bot]"
python3 "$cv" answer "$tmp/cv-event.json" "$tmp/cv-comments.json" --bot "github-actions[bot],tribrach-verification[bot]" > "$tmp/cv-reply.md"
has "is refuted here" "$tmp/cv-reply.md" "--bot takes a list, so the App's comment is answered from too"
ask "/tribrach why" "github-actions[bot]" Bot
expect "$(cat "$tmp/cv-reply.md")" "" "a bot's comment gets no answer"
ask "why did this fail?" "github-actions[bot]"
expect "$(cat "$tmp/cv-reply.md")" "" "a comment without a command gets no answer"
data=$(python3 "$cv" pack issue "$tmp/race/triage.jsonl" "$tmp/race/evidence.json")
ask "/tribrach why" "github-actions[bot]"
has "Triage says \*\*bug\*\*" "$tmp/cv-reply.md" "on an issue, /tribrach why gives triage's verdict"
has "second .charge.: finds none" "$tmp/cv-reply.md" "with the race's steps"
expect "$(grep -c "Rule it breaks" "$tmp/cv-reply.md")" 1 "and the broken rule once, as the variant that races"
has "(Check then insert: refuted" "$tmp/cv-reply.md" "named by that variant"
ask "/tribrach fix" "github-actions[bot]"
has "unique index" "$tmp/cv-reply.md" "and /tribrach fix its fix"

# "Which wins?": decisions from a conflict and a changed not-a-rule entry,
# and `/tribrach choose` recording one for people with write access only.
python3 - "$tmp" <<'PY2'
import json, sys
t = sys.argv[1]
ref = lambda i, s: {"id": i, "stamp": s * 16}
json.dump({"format": "tribrach.conflicts.v1", "title": "Conflicts", "conflicts": [{
    "first": {"name": "Retry gateway errors", "plain": "x", "requirements": [ref("FR-002", "a")]},
    "second": {"name": "Certificate failures are final", "plain": "y", "requirements": [ref("FR-003", "b")]},
    "where": "the start state reaches edge client, then receive 526", "state": "edge client", "op": "receive 526"}]},
    open(t + "/dc-conflicts.json", "w"))
line = lambda i, s, text, **k: {"id": i, "stamp": s * 16, "text": text, "rules": [], **k}
json.dump({"requirements": [line("FR-002", "a", "Retry 520 to 527.", status="current"),
                            line("FR-003", "b", "Never retry 526.", status="current"),
                            line("FR-009", "c", "A tuning preset is part of this feature.", status="not-a-rule-changed", why="a scope limit", was=["d" * 16])]},
          open(t + "/dc-head.json", "w"))
json.dump({"requirements": [line("FR-002", "e", "Retry 520 to 525.", status="current"),
                            line("FR-003", "b", "Never retry 526.", status="current"),
                            line("FR-009", "d", "No tuning preset is part of this feature.", status="not-a-rule")]},
          open(t + "/dc-base.json", "w"))
PY2
python3 "$cv" decide "$tmp/dc-conflicts.json" "$tmp/dc-head.json" "$tmp/dc-base.json" > "$tmp/dc.json"
expect "$(python3 -c 'import json,sys; d=json.load(open(sys.argv[1])); print(d["format"], [x["id"] for x in d["decisions"]])' "$tmp/dc.json")" \
  "tribrach.decisions.v1 ['conflict:FR-002+FR-003', 'not-a-rule:FR-009']" "a decision per conflict and per changed not-a-rule entry"
expect "$(python3 -c 'import json,sys; d=json.load(open(sys.argv[1]))["decisions"][0]; print([o["effect"] for o in d["options"]])' "$tmp/dc.json")" \
  "['revert', 'wins', 'narrow', 'discuss']" "the edited side of a conflict gets revert, wins, narrow, discuss"
python3 "$cv" cards "$tmp/dc.json" > "$tmp/dc.md"
has "A.\*\* Keep FR-003: revert the edit to FR-002" "$tmp/dc.md" "the card names the requirements in its options"
has "FR-009\*\* was: No tuning preset" "$tmp/dc.md" "a changed not-a-rule entry shows was and now"
data=$(python3 "$cv" pack pr "$tmp/rw-diff.json" "$tmp/rw-head.json" "$tmp/dc.json")
ask "/tribrach choose B 1" "github-actions[bot]"
has "Only people with write access" "$tmp/cv-reply.md" "without write access nothing is recorded"
if grep -q "tribrach-choice:" "$tmp/cv-reply.md"; then echo "FAIL a choice was recorded without write access"; exit 1; fi
echo "ok   and no choice record is written"
python3 "$cv" answer "$tmp/cv-event.json" "$tmp/cv-comments.json" --permission write > "$tmp/cv-reply.md"
has "Recorded \*\*B\*\* for decision 1: FR-002 wins" "$tmp/cv-reply.md" "with write access the choice is acknowledged"
expect "$(python3 -c 'import sys; sys.path.insert(0, sys.argv[2]); import converse as c; r = c.unblock(open(sys.argv[1]).read(), c.CHOICE); print(r["format"], r["decision"]["id"], r["option"]["effect"], r["by"], r["pr"])' "$tmp/cv-reply.md" "$root/actions/converse")" \
  "tribrach.choice.v1 conflict:FR-002+FR-003 wins visitor 5" "and carries a choice record"
python3 - "$tmp" "$data" "$(python3 "$cv" pack pr "$tmp/rw-diff.json" "$tmp/rw-head.json")" <<'PY2'
import json, sys
tmp, asked, plain = sys.argv[1:]
json.dump([{"user": {"login": "github-actions[bot]"}, "body": asked},
           {"user": {"login": "github-actions[bot]"}, "body": plain}], open(tmp + "/cv-comments.json", "w"))
PY2
python3 "$cv" answer "$tmp/cv-event.json" "$tmp/cv-comments.json" --permission write > "$tmp/cv-reply.md"
has "Recorded \*\*B\*\* for decision 1" "$tmp/cv-reply.md" "choose answers the card even when another feature's comment is newer"
ask "/tribrach choose B" "github-actions[bot]"
python3 "$cv" answer "$tmp/cv-event.json" "$tmp/cv-comments.json" --permission admin > "$tmp/cv-reply.md"
has "has 2 decisions: add which one" "$tmp/cv-reply.md" "with two decisions, a bare letter asks which"
ask "/tribrach choose G 2" "github-actions[bot]"
python3 "$cv" answer "$tmp/cv-event.json" "$tmp/cv-comments.json" --permission write > "$tmp/cv-reply.md"
has "Decision 2 has options A, B, C" "$tmp/cv-reply.md" "a letter that isn't an option lists the options"

# pr-check's thread layout.
th="$root/actions/pr-check/thread.py"
mkdir -p "$tmp/th"
python3 - "$tmp/th" <<'PY'
import json, os, sys
d = sys.argv[1]
fr2 = "The client MUST retry 502, 503 or 520 to 527."
fr3 = "The client MUST NOT retry 526."
reqs = [{"id": "FR-002", "stamp": "1" * 16, "text": fr2}, {"id": "FR-003", "stamp": "2" * 16, "text": fr3}]
dec = {"format": "tribrach.decisions.v1", "decisions": [{"id": "conflict:FR-002+FR-003", "kind": "conflict",
       "question": "FR-002 and FR-003 can't both hold.", "where": "w", "rules": ["Retried", "Final"],
       "requirements": reqs, "options": [{"letter": "A", "label": "Keep FR-003", "effect": "revert", "requirements": ["FR-002"]},
                                          {"letter": "B", "label": "FR-002 wins", "effect": "wins", "requirements": ["FR-003"]}]}]}
json.dump(dec, open(os.path.join(d, "decisions.json"), "w"))
side = lambda n, p, r: {"name": n, "plain": p, "requirements": [{"id": r, "stamp": "1" * 16}]}
json.dump({"format": "tribrach.conflicts.v1", "title": "t", "conflicts": [{"first": side("Retried", "Gateway errors are retried.", "FR-002"),
           "second": side("Final", "A 526 is never retried.", "FR-003"), "where": "w", "state": "s", "op": "o"}]},
          open(os.path.join(d, "conflicts.json"), "w"))
json.dump({"requirements": reqs}, open(os.path.join(d, "head.json"), "w"))
json.dump({"requirements": [dict(reqs[0], text="The client MUST retry 502, 503 or 520 to 524."), reqs[1]]}, open(os.path.join(d, "base.json"), "w"))
open(os.path.join(d, "cards.md"), "w").write("# Spec check\n\n## FR-002\n\n> x\n\n| Before | Action | After |\n| --- | --- | --- |\n| a | b | c |\n\n## FR-003\n\n> y\n\n**The model breaks this rule** in 1 of 2 situations\n")
dmd = "## Which wins?\n\n### Decision\n\nFR-002 and FR-003 can't both hold.\n"
open(os.path.join(d, "decisions.md"), "w").write(dmd)
open(os.path.join(d, "comment.md"), "w").write(
    "<!-- tribrach-evidence-check -->\n## Tribrach evidence check\n\nOverall evidence: was **checked**, now **refuted**.\n\n2 rules need a look:\n\n"
    "### A 526 is never retried.\n\n**What changed:** was checked, now refuted.\n\n### FR-003: The client MUST NOT retry 526.\n\n**What changed:** was checked, now refuted.\n\n"
    "<details><summary>Rule cards</summary>\n\ncards\n\n5 of the 9 situations the search reached fall under no rule.\n\n</details>\n\n" + dmd)
PY
(cd "$tmp/th" && python3 "$th" out comment.md --decisions-md decisions.md --decisions decisions.json \
  --conflicts conflicts.json --spec-head head.json --spec-base base.json --cards cards.md --summary-url https://x/runs/1)
expect "$(cut -d' ' -f1 "$tmp/th/out/parts" | paste -sd' ' -)" "lead rule-retried rule-final" "a thread: lead, then a comment per rule"
has '\[job summary\](https://x/runs/1)' "$tmp/th/out/lead.md" "the lead links the job summary for every card"
has "doesn't say what happens in 5 of the 9 situations" "$tmp/th/out/lead.md" "and counts what the spec doesn't say"
has '^| Retried | FR-002 | \*\*edited\*\* |$' "$tmp/th/out/lead.md" "the lead marks the edited requirement"
has '`/tribrach choose B`' "$tmp/th/out/lead.md" "each option shows its command"
has '^- The client MUST retry 502, 503 or 520 to 524.$' "$tmp/th/out/rule-retried.md" "an edited requirement shows as a diff"
expect "$(grep -c 'What changed' "$tmp/th/out/rule-final.md")" 1 "a rule's evidence shows once"
has 'Its requirement FR-003 fails the same way' "$tmp/th/out/rule-final.md" "and names its other requirements"
has 'model breaks this rule' "$tmp/th/out/rule-final.md" "its examples come from its card"
printf '<!-- tribrach-evidence-check -->\n## Tribrach evidence check\n\nNo rule lost evidence. Nothing here needs an owner'"'"'s approval.\n\n<details><summary>Rule cards</summary>\n\ncards\n\n</details>\n' > "$tmp/th/plain.md"
python3 "$th" "$tmp/th/plain" "$tmp/th/plain.md"
expect "$(wc -c < "$tmp/th/plain/parts" | tr -d ' ')" 0 "nothing needs a look: no comment"
has 'Nothing needs a look now' "$tmp/th/plain/resolved.md" "and one line for an earlier comment"
printf '## Tribrach evidence check\n\nOverall evidence: was **assumed**, now **checked**.\n\n<details><summary>Rule cards</summary>\n\ncards\n\n</details>\n' > "$tmp/th/gain.md"
python3 "$th" "$tmp/th/gain" "$tmp/th/gain.md" --summary-url https://x/runs/2
expect "$(cut -d' ' -f1 "$tmp/th/gain/parts")" lead "evidence gained: one short comment"
if grep -q 'Rule cards' "$tmp/th/gain/lead.md"; then echo "FAIL the short comment carries the cards"; exit 1; fi
echo "ok   without the cards"

# pr-check's comment bundle.
bundle="$root/actions/pr-check/bundle.py"
sha=0123456789abcdef0123456789abcdef01234567
printf '## Evidence\n' > "$tmp/c.md"
expect "$(python3 "$bundle" "$tmp/pb" "$tmp/c.md" 7 $sha feat/1 1 weaker,refuted)" tribrach-pr-comment-feat-1 "the bundle's artifact is named for its key"
expect "$(python3 -c 'import json,sys; d=json.load(open(sys.argv[1])); print(d["format"], d["pull_request"], d["key"], d["status"])' "$tmp/pb/pr-comment.json")" "tribrach.pr-comment.v1 7 feat/1 1" "its pr-comment.json"
expect "$(cat "$tmp/pb/comment.md")" "## Evidence" "and its comment.md"
expect "$(python3 "$bundle" "$tmp/pb2" "$tmp/c.md" 7 $sha "" 0 weaker)" tribrach-pr-comment "with no key, the plain name"
if python3 "$bundle" "$tmp/pb3" "$tmp/c.md" 7 nothex "" 0 x 2>/dev/null; then echo "FAIL a bad head was bundled"; exit 1; fi
echo "ok   a head that isn't a commit is refused"
if python3 "$bundle" "$tmp/pb3" "$tmp/c.md" 7 $sha 'a b' 0 x 2>/dev/null; then echo "FAIL a bad key was bundled"; exit 1; fi
echo "ok   a key with a space is refused"

rm -rf "$tmp"
