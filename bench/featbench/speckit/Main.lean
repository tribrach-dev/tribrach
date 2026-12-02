import Spec
import Tribrach.WhyNot

open Lean Tribrach.Logic SpecKit

def usage : String := "usage:
  ./why table                      every case in cases.json with the decisions the spec makes
  ./why <case-id>                  one case's decisions, each with its why tree
  ./why <case-id> facts            the facts encode produced for that case
  ./why <case-id> why <pred> [args...]
  ./why <case-id> whynot <pred> [args...]"

def readCases : IO (Array Json) := do
  let s ← IO.FS.readFile "cases.json"
  match Json.parse s >>= (·.getArr?) with
  | .ok a => return a
  | .error e => throw (IO.userError s!"cases.json: {e}")

def ioOf {α} : Except String α → IO α
  | .ok a => return a
  | .error e => throw (IO.userError e)

def idOf (cj : Json) : String := (cj.getObjValAs? String "id").toOption.getD "?"

def table : IO UInt32 := do
  for cj in ← readCases do
    let input ← ioOf (cj.getObjVal? "input")
    let note := (cj.getObjValAs? String "note").toOption.getD ""
    match model.run input with
    | .error e => IO.println s!"{idOf cj}: encode failed: {e}"
    | .ok (_, res) =>
      let outs := (model.outcomes res).map (·.1)
      let shown := if outs.isEmpty then "(no decision)" else ", ".intercalate outs
      IO.println s!"{idOf cj}: {shown}{if note.isEmpty then "" else s!"   -- {note}"}"
      if !res.complete then IO.println "  (search did not finish)"
  return 0

def explain (id : String) (rest : List String) : IO UInt32 := do
  let some cj := (← readCases).find? (fun cj => idOf cj == id)
    | IO.eprintln s!"no case {id} in cases.json"; return 2
  let (facts, res) ← ioOf (model.run (← ioOf (cj.getObjVal? "input")))
  match rest with
  | [] =>
    let outs := model.outcomes res
    IO.println s!"Decisions for {id}: {if outs.isEmpty then "none" else ", ".intercalate (outs.map (·.1))}"
    for (_, w) in outs do
      IO.println ""
      for l in w.explain model.templates model.rules do IO.println l
    return 0
  | ["facts"] =>
    for f in facts do IO.println s!"- {say model.templates f}"
    return 0
  | "why" :: pred :: args =>
    let goal : Fact := { pred, args }
    match res.db.find? (fun p => p.1 == goal) with
    | some (_, w) => for l in w.explain model.templates model.rules do IO.println l
    | none =>
      IO.println s!"{say model.templates goal} does not follow. Why not:"
      for l in whyNot facts model.rules res model.templates goal do IO.println l
    return 0
  | "whynot" :: pred :: args =>
    for l in whyNot facts model.rules res model.templates { pred, args } do IO.println l
    return 0
  | _ => IO.eprintln usage; return 2

/-- `neg` only looks at the facts `encode` gives; negating a predicate that a
rule derives would silently never block. Refuse such a model. -/
def negProblems : List String :=
  let derived := model.rules.map (·.head.pred)
  model.rules.flatMap (fun r => (r.neg.filter (fun a => derived.contains a.pred)).map (fun a =>
    s!"rule \"{r.name}\" negates `{a.pred}`, which a rule derives; `neg` only sees facts from `encode`. Compute that condition in `encode` instead, or state the positive cases."))

def main (args : List String) : IO UInt32 := do
  if !negProblems.isEmpty then
    for l in negProblems do IO.eprintln s!"error: {l}"
    return 1
  try
    match args with
    | ["table"] => table
    | id :: rest => explain id rest
    | _ => IO.eprintln usage; return 2
  catch e => IO.eprintln s!"error: {e}"; return 1
