import SpecKit

/-!
# Example spec: ticket refunds (replace this file with your own model)

Situation (one case in cases.json):

```json
{"days_before": 3, "kind": "standard", "event_cancelled": false, "already_refunded": false}
```

Decisions: `refund full`, `refund half`, `reject`.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

def encode (j : Json) : Except String (List Fact) := do
  let days ← getInt j "days_before"
  let kind ← getStr j "kind"
  return [fact "ticket" [kind]] ++
    when (days ≥ 7) (fact "early") ++
    when (1 ≤ days && days < 7) (fact "late") ++
    when (getBool j "event_cancelled" |>.toOption |>.getD false) (fact "cancelled") ++
    when (getBool j "already_refunded" |>.toOption |>.getD false) (fact "refunded")

def rules : List Rule := [
  { name := "early refund"
    head := atom "refund" [c "full"], body := [atom "early"], neg := [atom "refunded"] },
  { name := "late refund for flexible tickets"
    head := atom "refund" [c "half"], body := [atom "late", atom "ticket" [c "flexible"]], neg := [atom "refunded"] },
  { name := "cancelled event"
    head := atom "refund" [c "full"], body := [atom "cancelled"], neg := [atom "refunded"] },
  { name := "late standard ticket"
    head := atom "reject", body := [atom "late", atom "ticket" [c "standard"]], neg := [atom "cancelled"] },
  { name := "already refunded"
    head := atom "reject", body := [atom "refunded"] }
]

def templates : Templates := [
  ("ticket", "the ticket is $1"), ("early", "it is at least 7 days before"),
  ("late", "it is 1-6 days before"), ("cancelled", "the event is cancelled"),
  ("refunded", "it was already refunded"), ("refund", "refund $1"),
  ("reject", "reject the request")]

def model : SpecModel := { encode, rules, templates, decisions := ["refund", "reject"] }
