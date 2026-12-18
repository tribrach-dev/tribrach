#!/usr/bin/env python3
"""List, search and add Tribrach spec packs (tribrach.packs.v1).

    python packs.py list
    python packs.py find WORDS...
    python packs.py show NAME
    python packs.py add NAME [--lakefile lakefile.toml] [--dry-run]
    python packs.py check [--fetch]

The index is read from --index (a path or https URL), else $TRIBRACH_PACKS_INDEX,
else packs/index.json when this script runs inside a core checkout, else core's
main branch on GitHub. Standard library only (Python 3.10+, any OS).

`add` only appends a pinned [[require]] to lakefile.toml and prints the Lean to
start from; it never edits Lean files or chooses which rules a project inherits.
`check` validates an index; with --fetch it also fetches each pack at its rev
and confirms the ids the entry lists are the ids the pack defines.
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import urllib.request

FORMAT = "tribrach.packs.v1"
DEFAULT_URL = "https://raw.githubusercontent.com/tribrach-dev/tribrach/main/packs/index.json"
HERE = pathlib.Path(__file__).resolve().parent
REQUIRED = ["name", "summary", "git", "rev", "libs", "version", "license",
            "sources", "topics", "prefix", "rules"]


def fail(msg: str) -> None:
    print(msg, file=sys.stderr)
    sys.exit(1)


def index_source(arg: str | None) -> str:
    if arg:
        return arg
    if os.environ.get("TRIBRACH_PACKS_INDEX"):
        return os.environ["TRIBRACH_PACKS_INDEX"]
    local = HERE.parent.parent / "packs" / "index.json"
    return str(local) if local.exists() else DEFAULT_URL


def load(src: str) -> dict:
    try:
        if src.startswith("https://"):
            with urllib.request.urlopen(src, timeout=30) as r:
                text = r.read().decode("utf-8")
        else:
            text = pathlib.Path(src).read_text(encoding="utf-8")
        data = json.loads(text)
    except (OSError, ValueError) as e:
        fail(f"can't read the pack index at {src}: {e}")
    if data.get("format") != FORMAT:
        fail(f"{src} is not a {FORMAT} index")
    return data


def problems(data: dict) -> list[str]:
    out, names, ids = [], set(), {}
    for i, p in enumerate(data.get("packs", [])):
        where = p.get("name", f"packs[{i}]")
        missing = [k for k in REQUIRED if k not in p]
        extra = [k for k in p if k not in REQUIRED]
        if missing:
            out.append(f"{where}: missing {', '.join(missing)}")
            continue
        if extra:
            out.append(f"{where}: unknown field {', '.join(extra)}")
        if not re.fullmatch(r"specpack-[a-z0-9]+(-[a-z0-9]+)*", p["name"]):
            out.append(f"{where}: name must be specpack-<words>")
        if p["name"] in names:
            out.append(f"{where}: listed twice")
        names.add(p["name"])
        if not re.fullmatch(r"[0-9a-f]{40}", p["rev"]):
            out.append(f"{where}: rev must be a full commit hash")
        if not p["git"].startswith("https://"):
            out.append(f"{where}: git must be an https URL")
        if not p["libs"] or not all(re.fullmatch(r"[A-Z][A-Za-z0-9]*", l) for l in p["libs"]):
            out.append(f"{where}: libs must be Lean library names")
        if not re.fullmatch(r"[a-z0-9]+\.", p["prefix"]):
            out.append(f"{where}: prefix must look like 'http.'")
        if not p["rules"]:
            out.append(f"{where}: lists no rules")
        for r in p["rules"]:
            if not r.startswith(p["prefix"]):
                out.append(f"{where}: rule {r} doesn't start with {p['prefix']}")
            if r in ids:
                out.append(f"{where}: rule {r} is also in {ids[r]}")
            ids[r] = p["name"]
    return out


def fetched_ids(pack: dict) -> tuple[set[str], str]:
    """Rule ids and package name the pack defines at its rev."""
    with tempfile.TemporaryDirectory() as d:
        def git(*args: str) -> None:
            subprocess.run(["git", *args], cwd=d, check=True,
                           stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        git("init", "-q")
        git("fetch", "-q", "--depth", "1", pack["git"], pack["rev"])
        git("checkout", "-q", "FETCH_HEAD")
        root = pathlib.Path(d)
        lake = (root / "lakefile.toml").read_text(encoding="utf-8")
        m = re.search(r'^name\s*=\s*"([^"]+)"', lake, re.M)
        base = root / f"{pack['libs'][0]}.lean"
        files = [base] + sorted((root / pack["libs"][0]).rglob("*.lean"))
        text = "".join(f.read_text(encoding="utf-8") for f in files if f.exists())
        return set(re.findall(r'\bid := "([a-z0-9.-]+)"', text)), (m.group(1) if m else "")


def match(p: dict, words: list[str]) -> int:
    hay = " ".join([p["name"], p["summary"], *p["topics"], *p["sources"], *p["rules"]]).lower()
    return sum(1 for w in words if w.lower() in hay)


def cmd_list(data: dict, _a) -> None:
    for p in data["packs"]:
        print(f"{p['name']:<16} {len(p['rules']):>3} rules  {', '.join(p['sources'])}")
        print(f"{'':<16} {p['summary']}")


def cmd_find(data: dict, a) -> None:
    hits = sorted(((match(p, a.words), p) for p in data["packs"]), key=lambda t: -t[0])
    hits = [(n, p) for n, p in hits if n]
    if not hits:
        print("no pack matches; `list` shows them all")
        return
    for n, p in hits:
        rules = [r for r in p["rules"] if any(w.lower() in r for w in a.words)]
        print(f"{p['name']}: {p['summary']}")
        if rules:
            print("  matching rules: " + ", ".join(rules))


def get(data: dict, name: str) -> dict:
    for p in data["packs"]:
        if p["name"] == name:
            return p
    fail(f"no pack named {name}; `list` shows them all")


def require_block(p: dict) -> str:
    return f'[[require]]\nname = "{p["name"]}"\ngit = "{p["git"]}"\nrev = "{p["rev"]}"\n'


def lean_start(p: dict) -> str:
    lib = p["libs"][0]
    first = p["rules"][0]
    lines = [f"import {lib}", "open Tribrach", "",
             "-- Map your model onto the pack's vocabulary with a View, then inherit",
             "-- only the rules that apply, each with the requirements it meets.",
             "-- At the pack's defaults:",
             f"--   ({lib}.default \"{first}\").inherit ({lib}.default \"{first}\") view",
             "--     [Spec.req \"FR-001\" \"<stamp from `cards --spec SPEC.md`>\"]",
             "-- To set a parameter, call the pack's rule with it and keep the default as",
             "-- the second argument; Pack.check (TR1101) then prints the override to",
             "-- declare, which needs a ticket: override id upstream stamp why (ticket := ...).",
             "", "-- Rules in this pack:"]
    lines += [f"--   {r}" for r in p["rules"]]
    if len(p["libs"]) > 1:
        lines.append("-- Opt-in modules: " + ", ".join(p["libs"][1:]))
    return "\n".join(lines)


def cmd_show(data: dict, a) -> None:
    p = get(data, a.name)
    print(f"{p['name']} ({p['version']}, {p['license']})")
    print(p["summary"])
    print(f"sources: {', '.join(p['sources'])}")
    print(f"repository: {p['git']} at {p['rev'][:12]}")
    print("rules:")
    for r in p["rules"]:
        print(f"  {r}")
    if len(p["libs"]) > 1:
        print("opt-in modules: " + ", ".join(p["libs"][1:]))
    print("\nlakefile.toml:\n" + require_block(p))


def cmd_add(data: dict, a) -> None:
    p = get(data, a.name)
    lake = pathlib.Path(a.lakefile)
    if not lake.exists():
        fail(f"{lake} not found; run this in the project that will inherit the rules")
    text = lake.read_text(encoding="utf-8")
    if re.search(r'^name\s*=\s*"' + re.escape(p["name"]) + '"', text, re.M):
        print(f"{lake} already requires {p['name']}; change its rev by hand to move the pin")
    elif a.dry_run:
        print(f"would append to {lake}:\n" + require_block(p))
    else:
        sep = "" if text.endswith("\n\n") else ("\n" if text.endswith("\n") else "\n\n")
        lake.write_text(text + sep + require_block(p), encoding="utf-8", newline="\n")
        print(f"added {p['name']} at {p['rev'][:12]} to {lake}; next: lake update {p['name']}")
    print("\n" + lean_start(p))


def cmd_check(data: dict, a) -> None:
    errs = problems(data)
    if a.fetch and not errs:
        for p in data["packs"]:
            try:
                ids, name = fetched_ids(p)
            except (subprocess.CalledProcessError, OSError) as e:
                errs.append(f"{p['name']}: can't fetch {p['git']} at {p['rev']}: {e}")
                continue
            if name != p["name"]:
                errs.append(f"{p['name']}: the lakefile at rev names the package {name!r}")
            listed = set(p["rules"])
            for r in sorted(listed - ids):
                errs.append(f"{p['name']}: lists {r}, which the pack doesn't define at rev")
            for r in sorted(ids - listed):
                errs.append(f"{p['name']}: defines {r}, which the entry doesn't list")
    for e in errs:
        print(e, file=sys.stderr)
    if errs:
        sys.exit(1)
    print(f"{len(data['packs'])} packs ok" + (" (fetched)" if a.fetch else ""))


def main(argv: list[str]) -> None:
    ap = argparse.ArgumentParser(prog="packs.py", description="Tribrach spec packs")
    ap.add_argument("--index", help="path or https URL of a tribrach.packs.v1 index")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("list")
    f = sub.add_parser("find"); f.add_argument("words", nargs="+")
    s = sub.add_parser("show"); s.add_argument("name")
    d = sub.add_parser("add"); d.add_argument("name")
    d.add_argument("--lakefile", default="lakefile.toml"); d.add_argument("--dry-run", action="store_true")
    c = sub.add_parser("check"); c.add_argument("--fetch", action="store_true")
    a = ap.parse_args(argv)
    data = load(index_source(a.index))
    {"list": cmd_list, "find": cmd_find, "show": cmd_show, "add": cmd_add, "check": cmd_check}[a.cmd](data, a)


if __name__ == "__main__":
    main(sys.argv[1:])
