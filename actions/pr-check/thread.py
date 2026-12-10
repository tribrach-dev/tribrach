"""Split pr-check's comment into a thread: a lead comment and one comment
per rule involved (pr-check input `layout: thread`). The full rule cards
stay in the job summary, which the lead links to. When no rule lost
evidence and nothing needs a choice, there is no comment at all.

    python3 thread.py OUT_DIR COMMENT_MD [--decisions-md F] [--decisions F]
                      [--conflicts F] [--spec-head F] [--spec-base F]
                      [--cards F] [--summary-url URL]

COMMENT_MD is the single comment pr-check builds today (evidence diff, the
folded rule cards, the "Which wins?" card, the merge sides). Writes
OUT_DIR/parts, one "slug file" line per comment in posting order; slug
"lead" is the comment converse reads its data from. Only reads the core
formats (tribrach.decisions.v1, tribrach.conflicts.v1, the spec check of
`cards --spec --json`); missing or empty inputs mean "none".
"""
import json
import os
import re
import sys


def load(path):
    try:
        with open(path) as f:
            return json.load(f)
    except (OSError, ValueError, TypeError):
        return None


def read(path):
    try:
        with open(path) as f:
            return f.read()
    except (OSError, TypeError):
        return ""


def slug(text):
    s = re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")
    return s[:60] or "rule"


def sections(md, level):
    """Split markdown into (heading, body) at headings of exactly `level`
    #'s; the text before the first heading has heading None."""
    mark = "#" * level + " "
    out, head, buf = [], None, []
    for line in md.splitlines():
        if line.startswith(mark):
            out.append((head, "\n".join(buf)))
            head, buf = line[len(mark):].strip(), []
        else:
            buf.append(line)
    out.append((head, "\n".join(buf)))
    return out


def quote(text):
    return "\n".join("> " + l for l in text.splitlines())


def split_evidence(comment):
    """The evidence diff's headline and its per-claim sections ("### ...")
    up to the folded cards."""
    top = comment.split("<details>", 1)[0]
    top = top.split("\n## Which wins?", 1)[0]
    parts = sections(top, 3)
    head = parts[0][1]
    head = "\n".join(l for l in head.splitlines() if not l.startswith(("## Tribrach evidence check", "<!--"))).strip()
    return head, [(h, b.strip()) for h, b in parts[1:] if h]


def card_sections(cards):
    """Requirement id -> its section of the cards page ("## FR-002")."""
    out = {}
    for head, body in sections(cards, 2):
        if head:
            out[head.split()[0]] = body.strip()
    return out


def rule_index(conflicts, decisions, head_check):
    """Rule name -> {plain, requirements} for the rules the decisions name."""
    rules = {}
    for c in (conflicts or {}).get("conflicts", []):
        for side in (c["first"], c["second"]):
            rules.setdefault(side["name"], {"plain": side.get("plain", ""),
                                            "requirements": [r["id"] for r in side.get("requirements", [])]})
    order = []
    for d in (decisions or {}).get("decisions", []):
        for name in d.get("rules", []):
            if name not in order:
                order.append(name)
        if d.get("kind") == "not-a-rule-changed":
            rid = d["requirements"][0]["id"]
            name = f"{rid} (not a rule)"
            rules.setdefault(name, {"plain": "", "requirements": [rid]})
            if name not in order:
                order.append(name)
    return [(n, rules.get(n, {"plain": "", "requirements": []})) for n in order]


def lead(headline, decisions, texts, was, has_rules, owner, summary_url="", unstated=""):
    out = ["## Tribrach evidence check", ""]
    # The claim count ("3 rules need a look:") counts requirements too; the
    # rule comments below say it better.
    headline = re.sub(r"(?m)^\d+ rules? needs? a look:\n?", "", headline).strip()
    if headline:
        out += [headline, ""]
    if unstated:
        where = f" ([job summary]({summary_url}))" if summary_url else " (job summary)"
        out += [f"The spec doesn't say what happens in {unstated}{where}.", ""]
    ds = (decisions or {}).get("decisions", [])
    if ds:
        out += ["## Which wins?", "",
                "The check found something only a person can settle. Pick an option by replying "
                "with its command; the choice is recorded and the follow-up is the change it names.", ""]
    for i, d in enumerate(ds, 1):
        num = f" {i}" if len(ds) > 1 else ""
        out += [f"### Decision{num}", "", d["question"], ""]
        reqs = d.get("requirements", [])
        if reqs:
            out += ["| Rule | Requirement | In this pull request |", "| --- | --- | --- |"]
            for r in reqs:
                state = "**edited**" if r["id"] in was and was[r["id"]] != texts.get(r["id"]) else "unchanged"
                out.append(f"| {owner.get(r['id'], '')} | {r['id']} | {state} |")
            out.append("")
        for o in d["options"]:
            out += [f"- **{o['letter']}.** {o['label']}  ", f"  `/tribrach choose {o['letter']}{num}`"]
        out += ["", "People with write access can choose.", ""]
    if has_rules:
        cards = f"the [job summary]({summary_url})" if summary_url else "the job summary"
        out += [f"<sub>Each rule involved has its own comment below; every rule card is in {cards}.</sub>", ""]
    return "\n".join(out)


def rule_comment(name, rule, texts, was, cards, evidence):
    out = [f"### Rule: {name}", ""]
    if rule["plain"]:
        out += [quote(rule["plain"]), ""]
    for rid in rule["requirements"]:
        now, before = texts.get(rid), was.get(rid)
        if before is not None and now is not None and before != now:
            out += [f"**{rid}**, edited in this pull request:", "", "```diff", f"- {before}", f"+ {now}", "```", ""]
        elif now is not None:
            out += [f"**{rid}**", "", quote(now), ""]
    if evidence:
        # The rule's own claim first; its requirements' claims repeat it.
        evidence = sorted(evidence, key=lambda e: e[0] != rule["plain"])
        out += [evidence[0][1], ""]
        also = [h.split(":", 1)[0] if ":" in h else h for h, _ in evidence[1:]]
        if also:
            out += [("Its requirement " if len(also) == 1 else "Its requirements ")
                    + " and ".join(also) + (" fails" if len(also) == 1 else " fail") + " the same way.", ""]
    shown = [cards[r] for r in rule["requirements"] if r in cards]
    if shown:
        # One requirement's card holds the rule's examples; the quotes are above.
        body = "\n".join(l for l in shown[0].splitlines()
                         if not l.startswith(("> ", "Status:", "Rule **"))).strip()
        if body:
            out += ["<details><summary>Examples</summary>", "", body, "", "</details>", ""]
    return "\n".join(out)


def main(argv):
    out_dir, comment_md = argv[0], argv[1]
    opts = dict(zip(argv[2::2], argv[3::2]))
    comment = read(comment_md)
    decisions_md = read(opts.get("--decisions-md"))
    decisions = load(opts.get("--decisions"))
    conflicts = load(opts.get("--conflicts"))
    head_check = load(opts.get("--spec-head")) or {}
    base_check = load(opts.get("--spec-base")) or {}
    cards = card_sections(read(opts.get("--cards")))
    texts = {l["id"]: l["text"] for l in head_check.get("requirements", [])}
    was = {l["id"]: l["text"] for l in base_check.get("requirements", [])}
    for d in (decisions or {}).get("decisions", []):
        for r in d.get("requirements", []):
            texts.setdefault(r["id"], r.get("text"))
            if r.get("was") is not None:
                was[r["id"]] = r["was"]

    headline, evidence = split_evidence(comment)
    rules = rule_index(conflicts, decisions, head_check)
    os.makedirs(out_dir, exist_ok=True)
    parts = []

    def write(name, text):
        path = os.path.join(out_dir, name + ".md")
        with open(path, "w") as f:
            f.write(text.rstrip() + "\n")
        parts.append((name, path))

    used = set()
    bodies = []
    for name, rule in rules:
        ids = set(rule["requirements"])
        mine = [(h, b) for h, b in evidence
                if (h, b) not in used and (h == rule["plain"] or h.split(":", 1)[0] in ids)]
        used.update(mine)
        bodies.append(("rule-" + slug(name), rule_comment(name, rule, texts, was, cards, mine)))
    for h, b in evidence:
        if (h, b) not in used:
            bodies.append(("claim-" + slug(h), f"### {h}\n\n{b}\n"))

    if not bodies:
        # Nothing to look at: every rule kept its evidence and nothing needs
        # a choice, so no comment (the job summary still lists every card).
        # Anything else the check says (evidence gained, a merge side) stays,
        # without the cards.
        # An earlier comment from this check is edited down to resolved.md.
        with open(os.path.join(out_dir, "resolved.md"), "w") as f:
            f.write("## Tribrach evidence check\n\nNothing needs a look now: no rule lost evidence "
                    "and nothing needs a choice.\n")
        if headline and not headline.startswith("No rule lost evidence"):
            link = f" Every rule card is in the [job summary]({opts['--summary-url']})." if opts.get("--summary-url") else ""
            write("lead", f"## Tribrach evidence check\n\n{headline}{link}\n")
    else:
        owner = {rid: name for name, rule in rules for rid in rule["requirements"]}
        m = re.search(r"(\d+) of the (\d+) situations the search reached fall under no rule", comment)
        unstated = f"{m.group(1)} of the {m.group(2)} situations the search reached" if m else ""
        write("lead", lead(headline, decisions, texts, was, True, owner, opts.get("--summary-url", ""), unstated))
        for s, text in bodies:
            write(s, text)
    with open(os.path.join(out_dir, "parts"), "w") as f:
        f.writelines(f"{s} {p}\n" for s, p in parts)


if __name__ == "__main__":
    main(sys.argv[1:])
