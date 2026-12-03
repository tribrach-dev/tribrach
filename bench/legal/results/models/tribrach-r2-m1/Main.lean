import Law
import Tribrach.WhyNot

open Lean Tribrach.Logic SpecKit

def ioOf {α} : Except String α → IO α
  | .ok a => return a
  | .error e => throw (IO.userError e)

def negProblems : List String :=
  let derived := model.rules.map (·.head.pred)
  model.rules.flatMap (fun r => (r.neg.filter (fun a => derived.contains a.pred)).map (fun a =>
    s!"rule \"{r.name}\" negates `{a.pred}`, which a rule derives; `neg` only sees facts from `encode`. Compute that condition in `encode` instead, or state the positive cases."))

def showCase (file : String) (rest : List String) : IO UInt32 := do
  let input ← ioOf (Json.parse (← IO.FS.readFile file))
  let (facts, res) ← ioOf (model.run input)
  let derived := res.db.map (·.1)
  match rest with
  | [] =>
    let outs := model.outcomes res
    IO.println s!"Decisions: {if outs.isEmpty then "none" else ", ".intercalate (outs.map (·.1))}"
    for (_, w) in outs do
      for l in w.explain model.templates model.rules do IO.println l
    let (amt, trace) ← ioOf (amount input derived)
    IO.println "\nAmount:"
    for l in trace do IO.println s!"  {l}"
    IO.println s!"= {amt}"
    return 0
  | ["facts"] =>
    for f in facts do IO.println s!"- {say model.templates f}"
    return 0
  | "whynot" :: pred :: args =>
    for l in whyNot facts model.rules res model.templates { pred, args } do IO.println l
    return 0
  | _ => IO.eprintln "usage: ./why <case.json> [facts | whynot <pred> args...]"; return 2

def main (args : List String) : IO UInt32 := do
  if !negProblems.isEmpty then
    for l in negProblems do IO.eprintln s!"error: {l}"
    return 1
  try
    match args with
    | file :: rest => showCase file rest
    | _ => IO.eprintln "usage: ./why <case.json> [facts | whynot <pred> args...]"; return 2
  catch e => IO.eprintln s!"error: {e}"; return 1
