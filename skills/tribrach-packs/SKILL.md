---
name: tribrach-packs
description: Find, show and add Tribrach spec packs (shared Lean rules from RFCs, WCAG, platform guidelines) to a project. Use when a project's requirements may already be covered by a published pack, or the user asks which spec packs exist.
---

# Tribrach spec packs

A spec pack (`specpack-*`) holds rules written once from a public source,
such as the HTTP RFCs, as checkable Lean rules. A project inherits them
through `Tribrach.Pack` instead of writing its own. The packs are listed in
core's index (`packs/index.json`, format `tribrach.packs.v1`), each pinned
by commit. This skill reads that index with `packs.py`, which is in the same
folder as this file. The script uses only the Python standard library and
needs Python 3.10 or later.

## Commands

Run from the project's root:

- `python <skill dir>/packs.py list` lists every pack with its sources.
- `python <skill dir>/packs.py find WORDS...` matches words against names,
  summaries, topics, sources and rule ids, for example `find retry 429` or
  `find contrast focus`.
- `python <skill dir>/packs.py show NAME` shows the rules, the pinned commit
  and the `[[require]]` block.
- `python <skill dir>/packs.py add NAME` appends the pinned `[[require]]` to
  `lakefile.toml` and prints the Lean to start from. Use `--dry-run` to see
  the block first, and `--lakefile PATH` if the lakefile is elsewhere.

`--index PATH_OR_URL` (or `$TRIBRACH_PACKS_INDEX`) reads another index, such
as a team's private one in the same format. The default is core's index on
GitHub.

## How to use it with a spec

1. Read the project's requirements (for Spec Kit, `spec.md`; for pstack,
   the feature map; otherwise SPEC.md or the docs). Run `find` with the
   words they use.
2. For each requirement a pack rule might cover, show the person the pack
   rule's id, its source and its sentence (from `show`, or the pack's
   README). Ask whether the rule says what they mean. Don't decide that for
   them. A rule only belongs in the project if it fits as written.
3. Once they agree, run `add`, then `lake update NAME`. In Lean, inherit
   only the agreed rules, each with the `Spec.req` it meets.
4. A parameter set away from the pack's default needs a declared override
   with a ticket. Run the project's pack check: `TR1101` prints the exact
   `override` line to declare. Never edit a pack's rules to make a project
   pass. A rule that is wrong for everyone is an issue on the pack's
   repository.

The script never edits Lean files and never chooses rules. It only reads the
index and appends the pinned dependency.
