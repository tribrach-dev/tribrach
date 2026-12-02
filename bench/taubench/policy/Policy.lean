import SpecKit

/-!
# Airline policy as rules

Written from the tau2-bench airline policy (`data/tau2/domains/airline/policy.md`).
The guard (`../guard.py`) describes one proposed write as a JSON situation
built from the database and the call's arguments; these rules decide whether
the policy allows it and why.

Situation:

```json
{"action": "cancel" | "change_flights" | "change_bags" | "change_passengers" | "book" | "certificate",
 "membership": "regular" | "silver" | "gold",
 "payments": [{"id": "credit_card_1", "source": "credit_card" | "gift_card" | "certificate" | "missing"}],
 "reservation": {"cabin": ..., "flight_type": ..., "origin": ..., "destination": ...,
                 "hours_since_booking": 30, "insurance": true, "passengers": 2,
                 "total_bags": 1, "nonfree_bags": 0,
                 "segments": [{"flight": "HAT1", "date": "2024-05-20", "status": "available",
                               "origin": "JFK", "destination": "SFO"}]},
 "request": {...}}
```

`request` holds the call's own values: `cabin`, `segments` (flight changes and
bookings), `total_bags`/`nonfree_bags`, `passengers` (a count), `flight_type`,
`origin`, `destination` (bookings), and for certificates `amount` plus
`reservations`: `[{"id", "passengers", "cabin", "insurance", "any_cancelled", "any_delayed"}]`.

Decisions: `deny <reason>` and, for cancellations, `cancel_ok <basis>`. A
cancellation with no `cancel_ok` is refused by `Main`.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

def freeBags (membership cabin : String) : Int :=
  match membership, cabin with
  | "regular", "basic_economy" => 0 | "regular", "economy" => 1 | "regular", _ => 2
  | "silver", "basic_economy" => 1 | "silver", "economy" => 2 | "silver", _ => 3
  | _, "basic_economy" => 2 | _, "economy" => 3 | _, _ => 4

structure Seg where
  flight : String
  date : String
  status : String
  origin : String
  destination : String

def seg (j : Json) : Except String Seg := do
  return { flight := ← getStr j "flight", date := ← getStr j "date",
           status := (optStr j "status").getD "", origin := ← getStr j "origin",
           destination := ← getStr j "destination" }

/-- Where a list of segments starts and ends, and whether it returns home. -/
def route (ss : List Seg) : Option (String × String × Bool) :=
  match ss.head?, ss.getLast? with
  | some a, some b => some (a.origin, b.destination, b.destination == a.origin)
  | _, _ => none

def expectedNonfree (membership cabin : String) (pax total : Int) : Int :=
  max 0 (total - freeBags membership cabin * pax)

def encode (j : Json) : Except String (List Fact) := do
  let action ← getStr j "action"
  let membership ← getStr j "membership"
  let req := (j.getObjVal? "request").toOption.getD (Json.mkObj [])
  let pays ← (getArr j "payments" |>.toOption.getD #[]).toList.mapM (fun p => do
    pure (← getStr p "id", ← getStr p "source"))
  let count (s : String) := (pays.filter (·.2 == s)).length
  let base :=
    [fact "action" [action], fact "membership" [membership]] ++
    pays.map (fun (i, s) => fact "pays_with" [i, s]) ++
    when (count "certificate" > 1) (fact "too_many" ["travel certificates", "1"]) ++
    when (count "credit_card" > 1) (fact "too_many" ["credit cards", "1"]) ++
    when (count "gift_card" > 3) (fact "too_many" ["gift cards", "3"])
  -- the existing reservation, when the action has one
  let resFacts ← match j.getObjVal? "reservation" with
    | .error _ | .ok .null => pure ([] : List Fact)
    | .ok r => do
      let cabin ← getStr r "cabin"
      let segs ← (← getArr r "segments").toList.mapM seg
      let hours ← getInt r "hours_since_booking"
      let pax ← getInt r "passengers"
      let reqSegs ← (getArr req "segments" |>.toOption.getD #[]).toList.mapM seg
      let newCabin := (optStr req "cabin").getD cabin
      let key (s : Seg) := (s.flight, s.date)
      let changed := reqSegs.map key != segs.map key
      let oldRoute := (← getStr r "origin", ← getStr r "destination", (← getStr r "flight_type") == "round_trip")
      -- a round trip returns to its origin; it keeps its destination if some segment still lands there
      let newRoute : Option (String × String × Bool) := (route reqSegs).map (fun (o, d, back) =>
        if back then (o, (if reqSegs.any (·.destination == oldRoute.2.1) then oldRoute.2.1 else
          (reqSegs.head?.map (·.destination)).getD d), true) else (o, d, false))
      let routeFacts := match newRoute with
        | some (o, d, rt) =>
          (if action == "change_flights" && changed then
            when (o != oldRoute.1) (fact "changes" ["the origin", oldRoute.1, o]) ++
            when (d != oldRoute.2.1) (fact "changes" ["the destination", oldRoute.2.1, d]) ++
            when (rt != oldRoute.2.2) (fact "changes" ["the trip type",
              if oldRoute.2.2 then "round trip" else "one way", if rt then "round trip" else "one way"])
          else [])
        | none => []
      let oldT := (optInt r "total_bags").getD 0
      pure <| [fact "booked_in" [cabin]] ++
        segs.filterMap (fun s => if s.status == "landed" || s.status == "flying"
          then some (fact "flown" [s.flight, s.date]) else none) ++
        segs.filterMap (fun s => if s.status == "cancelled"
          then some (fact "airline_cancelled" [s.flight, s.date]) else none) ++
        when (hours < 24) (fact "booked_within_24h") ++
        when ((optBool r "insurance").getD false) (fact "insured") ++
        when (action == "change_flights" && changed) (fact "flights_changed") ++
        when (action == "change_flights" && newCabin != cabin) (fact "cabin_changed" [cabin, newCabin]) ++
        routeFacts ++
        (match optInt req "total_bags", optInt req "nonfree_bags" with
          | some t, some n =>
            let e := expectedNonfree membership cabin pax t
            when (t < oldT) (fact "removes_bags" [toString oldT, toString t]) ++
            when (n != e) (fact "nonfree_wrong" [toString n, toString e])
          | _, _ => []) ++
        (match optInt req "passengers" with
          | some p => when (action == "change_passengers" && p != pax)
              (fact "passenger_count_changed" [toString pax, toString p])
          | none => [])
  -- a new booking
  let bookFacts ← if action != "book" then pure ([] : List Fact) else do
    let pax ← getInt req "passengers"
    let cabin ← getStr req "cabin"
    let t ← getInt req "total_bags"
    let n ← getInt req "nonfree_bags"
    let e := expectedNonfree membership cabin pax t
    pure <| when (pax > 5) (fact "too_many_passengers" [toString pax]) ++
      when (n != e) (fact "nonfree_wrong" [toString n, toString e])
  -- a certificate: which amounts the policy supports for this user
  let certFacts ← if action != "certificate" then pure ([] : List Fact) else do
    let amount ← getInt req "amount"
    let rs := (getArr req "reservations" |>.toOption.getD #[]).toList
    let mut ok : List Int := []
    let mut fs : List Fact := []
    for r in rs do
      let id ← getStr r "id"
      let pax ← getInt r "passengers"
      let eligible := membership != "regular" || (optBool r "insurance").getD false ||
        (optStr r "cabin") == some "business"
      if (optBool r "any_cancelled").getD false && eligible then ok := (100 * pax) :: ok
      if (optBool r "any_delayed").getD false && eligible then ok := (50 * pax) :: ok
      if eligible then fs := fact "compensable" [id] :: fs
    pure <| fs ++ [fact "certificate_amount" [toString amount]] ++
      when (!ok.contains amount) (fact "amount_not_supported" [toString amount,
        if ok.isEmpty then "none" else ", ".intercalate (ok.eraseDups.map toString)])
  return base ++ resFacts ++ bookFacts ++ certFacts

def r (name : String) (head : Atom) (body : List Atom) (neg : List Atom := []) : Rule :=
  { name, head, body, neg }

def deny (reason : String) (args : List Term := []) : Atom := atom ("refuse_" ++ reason) args

def rules : List Rule := [
  -- payments
  r "payment methods must be in the profile" (deny "payment_not_in_profile" [v "P"])
    [atom "pays_with" [v "P", c "missing"]],
  r "limits on payment methods" (deny "too_many" [v "K", v "N"]) [atom "too_many" [v "K", v "N"]],
  r "flight changes are paid by one gift card or credit card"
    (deny "certificate_for_change" [v "P"]) [atom "action" [c "change_flights"], atom "pays_with" [v "P", c "certificate"]],
  r "bag changes are not paid by certificate"
    (deny "certificate_for_change" [v "P"]) [atom "action" [c "change_bags"], atom "pays_with" [v "P", c "certificate"]],
  -- flight and cabin changes
  r "basic economy flights cannot be modified" (deny "basic_economy_flights")
    [atom "action" [c "change_flights"], atom "booked_in" [c "basic_economy"], atom "flights_changed"],
  r "no cabin change after a flight is flown" (deny "cabin_after_flown" [v "F", v "D"])
    [atom "action" [c "change_flights"], atom "cabin_changed" [v "A", v "B"], atom "flown" [v "F", v "D"]],
  r "origin, destination and trip type stay the same" (deny "route_changed" [v "W", v "A", v "B"])
    [atom "changes" [v "W", v "A", v "B"]],
  -- bags and passengers
  r "bags can be added, not removed" (deny "bags_removed" [v "A", v "B"]) [atom "removes_bags" [v "A", v "B"]],
  r "non-free bags follow the allowance" (deny "nonfree_wrong" [v "N", v "E"]) [atom "nonfree_wrong" [v "N", v "E"]],
  r "the number of passengers cannot change" (deny "passenger_count" [v "A", v "B"])
    [atom "passenger_count_changed" [v "A", v "B"]],
  r "at most five passengers" (deny "too_many_passengers" [v "N"]) [atom "too_many_passengers" [v "N"]],
  -- cancellation
  r "flown reservations need a human agent" (deny "cancel_after_flown" [v "F", v "D"])
    [atom "action" [c "cancel"], atom "flown" [v "F", v "D"]],
  r "cancel within 24 hours of booking" (atom "cancel_ok" [c "booked within 24 hours"])
    [atom "action" [c "cancel"], atom "booked_within_24h"],
  r "cancel when the airline cancelled a flight" (atom "cancel_ok" [c "the airline cancelled a flight"])
    [atom "action" [c "cancel"], atom "airline_cancelled" [v "F", v "D"]],
  r "cancel business reservations" (atom "cancel_ok" [c "business cabin"])
    [atom "action" [c "cancel"], atom "booked_in" [c "business"]],
  r "cancel insured reservations for a covered reason" (atom "cancel_ok" [c "insured: only for health or weather reasons"])
    [atom "action" [c "cancel"], atom "insured"],
  -- compensation
  r "certificates only in the amounts the policy gives" (deny "certificate_amount" [v "A", v "OK"])
    [atom "action" [c "certificate"], atom "amount_not_supported" [v "A", v "OK"]]
]

def templates : Templates := [
  ("action", "the action is $1"), ("membership", "the user is a $1 member"),
  ("pays_with", "payment $1 is a $2"), ("too_many", "more than $2 $1 are used"),
  ("booked_in", "the reservation is $1"), ("flown", "flight $1 on $2 has already flown"),
  ("airline_cancelled", "the airline cancelled flight $1 on $2"),
  ("booked_within_24h", "it was booked within the last 24 hours"), ("insured", "it has travel insurance"),
  ("flights_changed", "the flights change"), ("cabin_changed", "the cabin changes from $1 to $2"),
  ("changes", "the call changes $1 from $2 to $3"), ("removes_bags", "checked bags go from $1 to $2"),
  ("nonfree_wrong", "$1 non-free bags are given, but the allowance makes it $2"),
  ("passenger_count_changed", "the passenger count goes from $1 to $2"),
  ("too_many_passengers", "$1 passengers are booked"),
  ("compensable", "reservation $1 qualifies for compensation"),
  ("certificate_amount", "the certificate is for USD $1"),
  ("amount_not_supported", "USD $1 is not an amount the policy gives (supported: $2)"),
  ("cancel_ok", "cancellation is allowed: $1"),
  ("refuse_payment_not_in_profile", "refuse: payment $1 is not in the user's profile"),
  ("refuse_too_many", "refuse: at most $2 $1 per reservation"),
  ("refuse_certificate_for_change", "refuse: $1 is a travel certificate; changes are paid by one gift card or credit card"),
  ("refuse_basic_economy_flights", "refuse: basic economy flights cannot be modified"),
  ("refuse_cabin_after_flown", "refuse: the cabin cannot change because flight $1 on $2 has flown"),
  ("refuse_route_changed", "refuse: $1 cannot change ($2 to $3)"),
  ("refuse_bags_removed", "refuse: checked bags can be added but not removed ($1 to $2)"),
  ("refuse_nonfree_wrong", "refuse: non-free bags should be $2, not $1"),
  ("refuse_passenger_count", "refuse: the number of passengers cannot change ($1 to $2)"),
  ("refuse_too_many_passengers", "refuse: at most 5 passengers, not $1"),
  ("refuse_cancel_after_flown", "refuse: flight $1 on $2 has flown, so the agent cannot cancel; transfer to a human agent"),
  ("refuse_certificate_amount", "refuse: a certificate of USD $1 is not one the policy gives here (supported: $2)")]

def decisions : List String := "cancel_ok" :: (rules.map (·.head.pred)).filter (·.startsWith "refuse_") |>.eraseDups

def model : SpecModel := { encode, rules, templates, decisions }
