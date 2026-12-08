"""Answer `/tribrach` commands left in pull request and issue comments.

    python3 converse.py pack pr DIFF HEAD [DECISIONS] # hint + data block for the PR check's comment
    python3 converse.py decide CONFLICTS SPEC_CHECK [BASE_SPEC_CHECK]  # decisions (JSON)
    python3 converse.py cards DECISIONS              # the "which wins?" cards (Markdown)
    python3 converse.py pack issue TRIAGE [EVIDENCE] # hint + data block for the triage digest
    python3 converse.py answer EVENT COMMENTS [--bot LOGIN]

The PR check and issue triage end their comments with a hidden data block
(`<!-- tribrach-data:... -->`, gzip + base64 JSON) holding what they found.
`answer` reads the comment that triggered the workflow, finds the newest
data block in a comment written by the bot (`--bot`, default
github-actions[bot]; data blocks in anyone else's comment are ignored, so
they can't be forged), and writes the reply to stdout. Nothing is built or
run: answers come only from what the checks already proved or replayed.

Commands (the first one in a comment counts):
    /tribrach why [N]   why the check failed, or why triage reached its verdict
    /tribrach fix [N]   the change that makes the rule hold again
    /tribrach rules     every claim the check knows and how strongly it holds
    /tribrach choose X [N]  pick option X of decision N (people with write access)
    /tribrach help      this list

Decisions: where the PR check finds two rules that can't both hold
(`cards conflicts --json`, tribrach.conflicts.v1) or a requirement declared
not a rule whose text changed (tribrach.spec-check.v1, not-a-rule-changed),
the comment carries a card asking a person which wins, with lettered
options derived from the finding alone (tribrach.decisions.v1; no model
writes them). `/tribrach choose` answers one: the reply quotes the option
and ends with a hidden choice record (`<!-- tribrach-choice:... -->`,
tribrach.choice.v1) that a tool such as the Spec Kit extension writes into
the spec's Clarifications.

The comment text is untrusted: only the command name and a number are read
from it, and neither is echoed back except as one of the names above.
"""
import base64
import gzip
import json
import re
import sys

MARK = "<!-- tribrach-data:"
CHOICE = "<!-- tribrach-choice:"
COMMANDS = ("why", "fix", "rules", "choose", "help")
WRITERS = ("admin", "maintain", "write")
LEVELS = ["refuted", "unchecked", "assumed", "tested", "checked", "proved"]


def key_of(sec, c):
    return f"contract:{c['contract']}" if c.get("contract") else f"{sec.get('name')}/{c.get('subject')}"


def name_of(c, key=""):
    return (c.get("headline") or c.get("subject") or c.get("statement") or key).rstrip(". ")


def slim(c):
    return {k: c[k] for k in ("headline", "subject", "statement", "source", "scope", "level", "trace", "fix") if k in c}


HINT = "<sub>Ask me in a comment: `/tribrach why` · `/tribrach fix` · `/tribrach rules` · `/tribrach help`</sub>"


def block(data, mark=MARK):
    raw = base64.b64encode(gzip.compress(json.dumps(data, separators=(",", ":")).encode())).decode()
    return f"{mark}{raw} -->"


def unblock(body, mark=MARK):
    m = re.search(re.escape(mark) + r"([A-Za-z0-9+/=]+) -->", body or "")
    if not m:
        return None
    try:
        return json.loads(gzip.decompress(base64.b64decode(m.group(1))))
    except (ValueError, OSError):
        return None


def pack_pr(diff, head, decisions=None):
    claims = {}
    for sec in head.get("sections", []):
        for c in sec.get("claims", []):
            claims[key_of(sec, c)] = slim(c)
    changed = [{"key": e["key"], "changes": e["changes"],
                "base": (e.get("base") or {}).get("level", "absent"),
                "head": (e.get("head") or {}).get("level", "absent"),
                "owners": e.get("owners", [])}
               for e in diff.get("entries", []) if e.get("changes") and e["changes"] != ["keyed"]]
    out = {"kind": "pr", "changed": changed, "claims": claims}
    if decisions and decisions.get("decisions"):
        out["decisions"] = decisions["decisions"]
    return out


# --- decisions: "which wins?" ----------------------------------------------

SCENARIO = re.compile(r"^US\d+-AS\d+$")


def ids(reqs, rule=None):
    """The requirements a rule states (acceptance scenarios only when it
    states nothing else), or the rule's name when it states none."""
    named = [r["id"] for r in reqs if not SCENARIO.match(r["id"])] or [r["id"] for r in reqs]
    if named:
        return " and ".join(named)
    return f"\"{rule['name']}\"" if rule else "this rule"


def changed_ids(head_check, base_check):
    """Requirement ids whose text differs from the base's (new ones too)."""
    if base_check is None:
        return set()
    base = {l["id"]: l["stamp"] for l in base_check.get("requirements", [])}
    return {l["id"] for l in head_check.get("requirements", []) if base.get(l["id"]) != l["stamp"]}


def with_text(refs, head_check):
    text = {l["id"]: l["text"] for l in (head_check or {}).get("requirements", [])}
    return [{"id": r["id"], "stamp": r["stamp"], **({"text": text[r["id"]]} if r["id"] in text else {})} for r in refs]


def lettered(options):
    return [{"letter": "ABCDEFGH"[i], **o} for i, o in enumerate(options)]


def conflict_decision(c, head_check, changed):
    first, second = c["first"], c["second"]
    fr, sr = first.get("requirements", []), second.get("requirements", [])
    edited = [side for side, refs in ((first, fr), (second, sr)) if any(r["id"] in changed for r in refs)]
    where = c["where"]
    name = lambda rule, refs: f"{ids(refs)} ({rule['name']})" if refs else ids(refs, rule)
    q = (f"{name(first, fr)} and {name(second, sr)} can't both hold. When {where}, "
         "both rules apply and no outcome satisfies both.")
    if len(edited) == 1:
        e, o = (first, second) if edited[0] is first else (second, first)
        er, orr = e.get("requirements", []), o.get("requirements", [])
        E, O = ids(er, e), ids(orr, o)
        options = [
            {"label": f"Keep {O}: revert the edit to {E}", "effect": "revert", "requirements": [r["id"] for r in er]},
            {"label": f"{E} wins: change {O} and the code to agree", "effect": "wins", "requirements": [r["id"] for r in orr]},
            {"label": f"Narrow {E} so it leaves this case ({c['op']} from {c['state']}) to {O}", "effect": "narrow", "requirements": [r["id"] for r in er]},
            {"label": "Neither as written: discuss before changing anything", "effect": "discuss", "requirements": []}]
    else:
        options = [
            {"label": f"{ids(fr, first)} wins: change {ids(sr, second)} and the code to agree", "effect": "wins", "requirements": [r["id"] for r in sr]},
            {"label": f"{ids(sr, second)} wins: change {ids(fr, first)} and the code to agree", "effect": "wins", "requirements": [r["id"] for r in fr]},
            {"label": "Neither as written: discuss before changing anything", "effect": "discuss", "requirements": []}]
    keys = sorted(r["id"] for r in fr + sr) or [first["name"], second["name"]]
    return {"id": "conflict:" + "+".join(keys), "kind": "conflict", "question": q, "where": where,
            "rules": [first["name"], second["name"]],
            "requirements": with_text(fr + sr, head_check), "options": lettered(options)}


def not_rule_decision(line, base_check):
    was = next((l["text"] for l in (base_check or {}).get("requirements", []) if l["id"] == line["id"]), None)
    q = (f"{line['id']} changed. It is declared not a rule ({line['why']}), so no rule checks it, "
         "and only a person can say whether the change is meant.")
    options = [
        {"label": "Intended: it is still not a rule (record the new text)", "effect": "restamp", "requirements": [line["id"]]},
        {"label": "Not intended: revert the edit", "effect": "revert", "requirements": [line["id"]]},
        {"label": "It describes behaviour now: write a rule for it", "effect": "write-rule", "requirements": [line["id"]]}]
    req = {"id": line["id"], "stamp": line["stamp"], "text": line["text"]}
    if was is not None:
        req["was"] = was
    return {"id": "not-a-rule:" + line["id"], "kind": "not-a-rule-changed", "question": q,
            "requirements": [req], "options": lettered(options)}


def decide(conflicts, head_check, base_check=None):
    """tribrach.decisions.v1: one card per conflict and per changed not-a-rule entry."""
    changed = changed_ids(head_check or {}, base_check)
    out = [conflict_decision(c, head_check, changed) for c in (conflicts or {}).get("conflicts", [])]
    out += [not_rule_decision(l, base_check) for l in (head_check or {}).get("requirements", [])
            if l.get("status") == "not-a-rule-changed"]
    return {"format": "tribrach.decisions.v1", "decisions": out}


def render_cards(decisions):
    ds = decisions.get("decisions", [])
    if not ds:
        return ""
    out = ["## Which wins?", "",
           "The check found something only a person can settle. Pick an option with a comment; "
           "the choice is recorded and the follow-up is the change it names.", ""]
    for i, d in enumerate(ds, 1):
        num = f" {i}" if len(ds) > 1 else ""
        out += [f"### Decision{num}", "", d["question"], ""]
        reqs = []
        for r in d["requirements"]:
            if r.get("was") is not None:
                reqs += [f"- **{r['id']}** was: {r['was']}", f"- **{r['id']}** now: {r.get('text', '')}"]
            elif r.get("text"):
                reqs += [f"- **{r['id']}**: {r['text']}"]
        out += (reqs + [""] if reqs else []) + [f"- **{o['letter']}.** {o['label']}" for o in d["options"]] + [""]
        out += [f"Reply `/tribrach choose {d['options'][0]['letter']}{num}` (any letter above). "
                "People with write access can choose.", ""]
    return "\n".join(out)



def pack_issue(res, evidence):
    rules = []
    if evidence:
        names = [q for t in res.get("evidence", []) + ([res["atOnce"]["problem"]] if res.get("atOnce") else [])
                 for q in re.findall(r'"([^"]+)"', t)]
        for sec in evidence.get("sections", []):
            for c in sec.get("claims", []):
                text = " ".join(str(c.get(k, "")) for k in ("headline", "statement", "subject")).lower()
                if any(n.lower() in text for n in names):
                    rules.append(slim(c))
    # One line per rule: where variants share a name (the design that races
    # and the one that doesn't), keep the weakest, which is the one broken.
    rank = lambda r: LEVELS.index(r.get("level")) if r.get("level") in LEVELS else len(LEVELS)
    weakest = {}
    for r in rules:
        if name_of(r) not in weakest or rank(r) < rank(weakest[name_of(r)]):
            weakest[name_of(r)] = r
    rules = list(weakest.values())
    keep = ("verdict", "outcome", "confidence", "reason", "evidence", "atOnce", "model")
    return {"kind": "issue", "triage": {k: res[k] for k in keep if k in res}, "rules": rules}


def command(body):
    """The first `/tribrach <command> [N]` in the comment, or None. For
    `choose`, the second value is (letter, N)."""
    for line in (body or "").splitlines():
        m = re.search(r"(?:^|\s)/tribrach[ \t]+choose(?:[ \t]+([A-Ha-h])\b)?(?:[ \t]+(\d{1,3}))?", line, re.I)
        if m:
            return "choose", ((m.group(1) or "").upper() or None, int(m.group(2)) if m.group(2) else None)
        m = re.search(r"(?:^|\s)/tribrach(?:[ \t]+(\w+))?(?:[ \t]+(\d{1,3}))?\b", line, re.I)
        if m:
            name = (m.group(1) or "help").lower()
            return (name if name in COMMANDS else "unknown"), (int(m.group(2)) if m.group(2) else None)
    return None


HELP = ["You can ask me, one command per comment:", "",
        "- `/tribrach why [N]`: why the check failed (or why triage reached its verdict), with the shortest failing case",
        "- `/tribrach fix [N]`: the change that makes the rule hold again",
        "- `/tribrach rules`: every claim the check knows and how strongly it holds",
        "- `/tribrach choose X [N]`: pick option X of a \"Which wins?\" card (people with write access)",
        "- `/tribrach help`: this list", "",
        "N picks one rule when several changed. My answers come from the check's own results, never from a guess."]


def failing(data):
    return [e for e in data["changed"] if set(e["changes"]) & {"weaker", "refuted", "removed"}] or data["changed"]


def pick(items, n):
    if n is None:
        return items, ""
    if 1 <= n <= len(items):
        return [items[n - 1]], ""
    return [], f"There is no rule {n} here; this check has {len(items)}."


def why_pr(data, n):
    items, err = pick(failing(data), n)
    if err:
        return [err]
    if not items:
        return ["Nothing changed for any rule on this pull request, so there is nothing to explain."]
    out = []
    for i, e in enumerate(items, 1):
        c = data["claims"].get(e["key"], {})
        num = f"{n or i}. " if len(failing(data)) > 1 else ""
        extra = [x for x in e["changes"] if x != e["head"]]
        out += [f"**{num}{name_of(c, e['key'])}** was {e['base']} on the base and is {e['head']} here"
                + (f" ({', '.join(extra)})." if extra else "."), ""]
        if c.get("statement"):
            out += [f"The claim: {c['statement']}", ""]
        if c.get("source"):
            out += [f"Evidence: {c['source']}" + (f" ({c['scope']})" if c.get("scope") else ""), ""]
        if c.get("trace"):
            out += ["", "The shortest way it breaks:", ""] + [f"{j}. {s}" for j, s in enumerate(c["trace"], 1)]
        if e.get("owners"):
            out += ["", "Owners who should look: " + ", ".join(e["owners"])]
        out += [""]
    return out


def fix_pr(data, n):
    items, err = pick(failing(data), n)
    if err:
        return [err]
    out = []
    for e in items:
        c = data["claims"].get(e["key"], {})
        if c.get("fix"):
            out += [f"**{name_of(c, e['key'])}:** {c['fix']}"]
        elif e["head"] == "absent":
            out += [f"**{name_of(c, e['key'])}:** the rule was removed. Put it back, or have its owners agree to drop it."]
        else:
            out += [f"**{name_of(c, e['key'])}:** no ready-made fix. It was {e['base']} and is {e['head']} now: "
                    "restore the evidence it had (the proof, test or check named by `/tribrach why`)."]
    return out or ["Nothing failed here, so there is nothing to fix."]


def rules_pr(data):
    claims = sorted(data["claims"].items(), key=lambda kv: (LEVELS.index(kv[1].get("level")) if kv[1].get("level") in LEVELS else 0))
    changed = {e["key"] for e in data["changed"]}
    out = [f"{len(claims)} claims, weakest first:", "", "| Rule | Claim | Level here | Changed |", "|---|---|---|---|"]
    out += [f"| {name_of(c, k).replace('|', '/')} | {str(c.get('subject', '')).replace('|', '/')} | "
            f"{c.get('level', '?')} | {'yes' if k in changed else ''} |" for k, c in claims]
    return out


def why_issue(data, n):
    t = data["triage"]
    out = [f"Triage says **{t.get('outcome')}** ({t.get('verdict', '').replace('-', ' ')}, "
           f"{t.get('confidence', {}).get('level', '?')} confidence) because:", ""]
    out += [f"- {e}" for e in t.get("evidence", [])]
    race = t.get("atOnce")
    if race:
        out += ["", f"It reproduces when operations run at once ({race['variant']}):", ""]
        out += [f"{i}. {s}" for i, s in enumerate(race["trace"], 1)] + [f"{len(race['trace']) + 1}. ends there: {race['problem']}"]
    for r in data.get("rules", []):
        variant = f"{r['subject']}: " if r.get("subject") else ""
        out += ["", f"Rule it breaks: **{name_of(r)}** ({variant}{r.get('level')}, {r.get('source')})"]
    return out


def fix_issue(data, n):
    t = data["triage"]
    race = t.get("atOnce") or {}
    if race.get("fix"):
        return [f"**Fix:** {race['fix']}"]
    fixes = [f"**{name_of(r)}:** {r['fix']}" for r in data.get("rules", []) if r.get("fix")]
    if fixes:
        return fixes
    if t.get("verdict") == "code-bug":
        return ["No ready-made fix, but the replay in the digest above is a failing test case: "
                "make the app pass it and the bug is fixed."]
    return [f"Triage found no bug to fix here ({t.get('verdict', '').replace('-', ' ')})."]


def rules_issue(data):
    rules = data.get("rules", [])
    if not rules:
        return ["Triage didn't tie this report to any rule in the project's evidence report."]
    return ["Rules this report touches:", ""] + [f"- **{name_of(r)}**: {r.get('level')} ({r.get('source')})" for r in rules]


def choose(data, pick_, event, permission):
    letter, n = pick_
    ds = data.get("decisions", [])
    comment = event.get("comment", {})
    who = (comment.get("user") or {}).get("login")
    if not ds:
        return ["There is no open decision on this pull request: the check found nothing only a person can settle."], None
    if permission not in WRITERS:
        return [f"Only people with write access to the repository can choose, so I didn't record this. "
                "Someone who can merge here can reply with the same command."], None
    if n is None and len(ds) > 1:
        return [f"This check has {len(ds)} decisions: add which one, such as `/tribrach choose {letter or 'A'} 1`."], None
    n = n or 1
    if not 1 <= n <= len(ds):
        return [f"There is no decision {n} here; this check has {len(ds)}."], None
    d = ds[n - 1]
    opt = next((o for o in d["options"] if o["letter"] == letter), None)
    if opt is None:
        letters = ", ".join(o["letter"] for o in d["options"])
        return [f"Decision {n} has options {letters}: reply with one of them, such as `/tribrach choose {d['options'][0]['letter']}{'' if len(ds) == 1 else ' ' + str(n)}`."], None
    issue = event.get("issue", {})
    record = {"format": "tribrach.choice.v1", "decision": {k: d[k] for k in ("id", "kind", "question", "requirements") if k in d},
              "option": opt, "by": who, "at": comment.get("created_at"), "comment": comment.get("html_url"),
              "pr": issue.get("number")}
    nexts = {"revert": "revert the edit, so the requirements are as they were",
             "wins": f"change {', '.join(opt['requirements']) or 'the other requirements'} to agree, then the rules and the code",
             "narrow": f"reword {', '.join(opt['requirements'])} so it leaves this case alone, then its rule",
             "discuss": "nothing changes yet; settle it in the discussion, then choose again",
             "restamp": f"record the new stamp on {', '.join(opt['requirements'])}'s not-a-rule entry",
             "write-rule": f"write a rule for {', '.join(opt['requirements'])} in place of its not-a-rule entry"}
    body = [f"Recorded **{opt['letter']}** for decision {n}: {opt['label']}." + (f" Chosen by @{who}." if who else ""), "",
            f"Next: {nexts.get(opt['effect'], 'make the change it names')}. The choice goes into the spec's "
            "Clarifications, so it stays with the requirements; the check goes green once the follow-up is pushed."]
    return body, record


def answer(event, comments, bot, permission="write"):
    comment = event.get("comment", {})
    if (comment.get("user") or {}).get("type") == "Bot":
        return ""
    found = command(comment.get("body"))
    if not found:
        return ""
    name, n = found
    who = (comment.get("user") or {}).get("login")
    shown = (" " + " ".join(str(x) for x in n if x)) if name == "choose" and n else ((" " + str(n)) if n else "")
    lines = [f"> `/tribrach{(' ' + name) if name != 'unknown' else ''}{shown}`" + (f" (@{who})" if who else ""), ""]
    if name in ("help", "unknown"):
        if name == "unknown":
            lines += ["I don't know that command.", ""]
        return "\n".join(lines + HELP) + "\n"
    data = None
    bots = {b.strip() for b in bot.split(",") if b.strip()}
    for c in comments:
        if (c.get("user") or {}).get("login") in bots:
            found_ = unblock(c.get("body"))
            # `choose` answers the newest check that asked something: with a
            # comment per feature, another feature's may be newer.
            if found_ and (name != "choose" or found_.get("decisions") or data is None or not data.get("decisions")):
                data = found_
    if data is None:
        where = "pull request" if event.get("issue", {}).get("pull_request") else "issue"
        return "\n".join(lines + [f"No Tribrach check has run on this {where} yet, so I have nothing to go on. "
                                  "Push a commit (or edit the issue) and ask again."]) + "\n"
    record = None
    if name == "choose":
        body, record = choose(data, n, event, permission) if data["kind"] == "pr" else (["Choices are only for pull request checks."], None)
        tail = "\n\n" + block(record, CHOICE) if record else ""
        return "\n".join(lines + body).rstrip() + "\n\n" + HINT + tail + "\n"
    if data["kind"] == "pr":
        body = {"why": lambda: why_pr(data, n), "fix": lambda: fix_pr(data, n), "rules": lambda: rules_pr(data)}[name]()
    else:
        body = {"why": lambda: why_issue(data, n), "fix": lambda: fix_issue(data, n), "rules": lambda: rules_issue(data)}[name]()
    return "\n".join(lines + body).rstrip() + "\n\n" + HINT + "\n"


if __name__ == "__main__":
    def arg(name, default=None):
        return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else default
    load = lambda p: json.load(open(p))
    a = sys.argv[1:]
    if a[:2] == ["pack", "pr"] and len(a) >= 4:
        print(HINT + "\n" + block(pack_pr(load(a[2]), load(a[3]), load(a[4]) if len(a) > 4 and a[4] else None)))
    elif a[:1] == ["decide"] and len(a) >= 3:
        opt = lambda p: load(p) if p and __import__("os").path.getsize(p) else None
        print(json.dumps(decide(opt(a[1]), opt(a[2]), opt(a[3]) if len(a) > 3 else None), indent=2))
    elif a[:1] == ["cards"] and len(a) >= 2:
        sys.stdout.write(render_cards(load(a[1])))
    elif a[:2] == ["pack", "issue"] and len(a) >= 3:
        res = next(json.loads(l) for l in open(a[2]) if l.startswith("{"))
        print(HINT + "\n" + block(pack_issue(res, load(a[3]) if len(a) > 3 and a[3] else None)))
    elif a[:1] == ["answer"] and len(a) >= 3:
        sys.stdout.write(answer(load(a[1]), load(a[2]), arg("--bot", "github-actions[bot]"), arg("--permission", "none")))
    else:
        sys.exit(__doc__)
