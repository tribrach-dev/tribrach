import Policy
import Tribrach.WhyNot

open Lean Tribrach.Logic SpecKit

/-!
`policy decide` reads one situation (JSON) on stdin and prints the verdict:
`{"allow": bool, "refusals": [sentence], "why": [line], "notes": [sentence]}`.
`policy table` decides every case in cases.json (the test plan).
-/

def ioOf {α} : Except String α → IO α
  | .ok a => return a
  | .error e => throw (IO.userError e)

structure Verdict where
  allow : Bool
  refusals : List String
  why : List String
  notes : List String

def verdict (input : Json) : Except String Verdict := do
  let (_, res) ← model.run input
  let outs := res.db.filter (fun p => model.decisions.contains p.1.pred)
  let refusals := outs.filter (·.1.pred.startsWith "refuse_")
  let oks := outs.filter (·.1.pred == "cancel_ok")
  let isCancel := (getStr input "action").toOption == some "cancel"
  let noBasis := isCancel && oks.isEmpty
  let notes := oks.map (fun p => say model.templates p.1)
  let why := refusals.flatMap (fun p => p.2.explain model.templates model.rules)
  let sentences := refusals.map (fun p => say model.templates p.1) ++
    (if noBasis then ["refuse: none of the cancellation conditions holds (booked within 24 hours, airline cancelled a flight, business cabin, insurance with a covered reason)"] else [])
  return { allow := sentences.isEmpty, refusals := sentences, why, notes }

def Verdict.json (v : Verdict) : Json :=
  Json.mkObj [("allow", v.allow), ("refusals", toJson v.refusals), ("why", toJson v.why), ("notes", toJson v.notes)]

def table : IO UInt32 := do
  let cases ← ioOf (Json.parse (← IO.FS.readFile "cases.json") >>= (·.getArr?))
  let mut bad := 0
  for cj in cases do
    let id := (cj.getObjValAs? String "id").toOption.getD "?"
    let want := (cj.getObjValAs? Bool "allow").toOption
    match verdict (← ioOf (cj.getObjVal? "input")) with
    | .error e => IO.println s!"{id}: encode failed: {e}"; bad := bad + 1
    | .ok v =>
      let mark := match want with
        | some w => if w == v.allow then "ok  " else "DIFF"
        | none => "    "
      if want.isSome && want != some v.allow then bad := bad + 1
      IO.println s!"{mark} {id}: {if v.allow then "allow" else "refuse"}{if v.notes.isEmpty then "" else s!" [{"; ".intercalate v.notes}]"}"
      for s in v.refusals do IO.println s!"       {s}"
  return if bad == 0 then 0 else 1

def negProblems : List String :=
  let derived := model.rules.map (·.head.pred)
  model.rules.flatMap (fun r => (r.neg.filter (fun a => derived.contains a.pred)).map (fun a =>
    s!"rule \"{r.name}\" negates derived `{a.pred}`"))

def main (args : List String) : IO UInt32 := do
  if !negProblems.isEmpty then
    for l in negProblems do IO.eprintln s!"error: {l}"
    return 1
  try
    match args with
    | ["table"] => table
    | ["decide"] =>
      let input ← ioOf (Json.parse (← (← IO.getStdin).readToEnd))
      IO.println (← ioOf (verdict input)).json.compress
      return 0
    | ["facts"] =>
      let input ← ioOf (Json.parse (← (← IO.getStdin).readToEnd))
      for f in (← ioOf (model.encode input)) do IO.println (say model.templates f)
      return 0
    | _ => IO.eprintln "usage: policy table | policy decide < situation.json"; return 2
  catch e => IO.eprintln s!"error: {e}"; return 1
