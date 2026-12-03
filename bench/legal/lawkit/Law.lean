import SpecKit

/-!
# The statute as a model (replace this example with your own)

`encode` turns one case (JSON you design) into given facts. `rules` decide the
legal status questions (who is married, who is a dependent, which section
applies), each with a why tree. `amount` then computes the number from the
case and the decided facts, and returns a trace of each step.

Example: a toy flat tax, 10% of income above an exemption of 1000 per person,
where a person counts if they are the taxpayer or a dependent child under 19.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

def encode (j : Json) : Except String (List Fact) := do
  let ppl ← getArr j "people"
  let year ← getInt j "year"
  let fs ← ppl.toList.mapM (fun p => do
    let n ← getStr p "name"
    let born ← getInt p "born"
    pure <| [fact "person" [n]] ++
      when ((optStr p "parent").isSome) (fact "child_of" [n, (optStr p "parent").getD ""]) ++
      when (year - born < 19) (fact "under_19" [n]))
  pure (fact "taxpayer" [← getStr j "taxpayer"] :: fs.flatten)

def rules : List Rule := [
  { name := "§A(1) the taxpayer counts", head := atom "counts" [v "X"], body := [atom "taxpayer" [v "X"]] },
  { name := "§A(2) a dependent child under 19 counts", head := atom "counts" [v "C"],
    body := [atom "taxpayer" [v "T"], atom "child_of" [v "C", v "T"], atom "under_19" [v "C"]] }
]

def templates : Templates := [("taxpayer", "$1 is the taxpayer"), ("person", "$1 is a person"),
  ("child_of", "$1 is a child of $2"), ("under_19", "$1 is under 19"), ("counts", "$1 counts for the exemption")]

def amount (j : Json) (decided : List Fact) : Except String (Int × List String) := do
  let income ← getInt j "income"
  let n := (decided.filter (·.pred == "counts")).length
  let exemption := 1000 * n
  let taxable := max 0 (income - exemption)
  let tax := taxable / 10
  pure (tax, [s!"exemption = 1000 × {n} = {exemption}", s!"taxable = max 0 ({income} - {exemption}) = {taxable}",
              s!"tax = 10% of {taxable} = {tax}"])

def model : SpecModel := { encode, rules, templates, decisions := ["counts"] }
