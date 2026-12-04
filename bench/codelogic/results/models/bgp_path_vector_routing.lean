import SpecKit

/-!
# BGP best-route selection (`select_best_route` in ../model.py) as rules

Each `return` of the Python is a rule named after its line in model.py.
`encode` computes every condition the code tests as a given fact (`neg` only
sees given facts). Decisions: `route1`, `route2`, `tie`.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  lp1 : Int
  as1 : Int
  o1 : Nat      -- 0 IGP, 1 EGP, 2 INCOMPLETE
  med1 : Int
  em1 : Bool
  lp2 : Int
  as2 : Int
  o2 : Nat
  med2 : Int
  em2 : Bool
  sameAs : Bool
  mode : Nat    -- 0 ALWAYS_COMPARE, 1 ONLY_SAME_AS, 2 NEVER_COMPARE
deriving Repr, Inhabited

def originOf (s : String) : Except String Nat :=
  match s with
  | "IGP" => .ok 0 | "EGP" => .ok 1 | "INCOMPLETE" => .ok 2
  | _ => .error s!"bad origin {s}"

def modeOf (s : String) : Except String Nat :=
  match s with
  | "ALWAYS_COMPARE" => .ok 0 | "ONLY_SAME_AS" => .ok 1 | "NEVER_COMPARE" => .ok 2
  | _ => .error s!"bad med_mode {s}"

def Input.ofJson (j : Json) : Except String Input := do
  pure { lp1 := ← getInt j "r1_local_pref", as1 := ← getInt j "r1_as_path",
         o1 := ← originOf (← getStr j "r1_origin"), med1 := ← getInt j "r1_med",
         em1 := ← getBool j "r1_emergency",
         lp2 := ← getInt j "r2_local_pref", as2 := ← getInt j "r2_as_path",
         o2 := ← originOf (← getStr j "r2_origin"), med2 := ← getInt j "r2_med",
         em2 := ← getBool j "r2_emergency",
         sameAs := ← getBool j "same_as", mode := ← modeOf (← getStr j "med_mode") }

def originName : Nat → String | 0 => "IGP" | 1 => "EGP" | _ => "INCOMPLETE"
def modeName : Nat → String | 0 => "ALWAYS_COMPARE" | 1 => "ONLY_SAME_AS" | _ => "NEVER_COMPARE"

def Input.toJson (i : Input) : Json := Json.mkObj [
  ("r1_local_pref", i.lp1), ("r1_as_path", i.as1), ("r1_origin", originName i.o1), ("r1_med", i.med1),
  ("r1_emergency", i.em1),
  ("r2_local_pref", i.lp2), ("r2_as_path", i.as2), ("r2_origin", originName i.o2), ("r2_med", i.med2),
  ("r2_emergency", i.em2),
  ("same_as", i.sameAs), ("med_mode", modeName i.mode)]

/-! Conditions, shared by the facts and by `direct`. -/

def deadZone (a m : Int) : Bool := decide (250 ≤ a) && decide (a ≤ 254) && decide (95 ≤ m) && decide (m ≤ 105)
def valid (lp a m : Int) : Bool := decide (lp ≥ 50) && decide (a ≤ 255) && !deadZone a m
def emerg (e : Bool) (m : Int) : Bool := e && decide (m < 100)
def compareMed (mode : Nat) (same : Bool) : Bool :=
  if mode == 0 then true else if mode == 1 then same else false

def facts (i : Input) : List Fact :=
  let v1 := valid i.lp1 i.as1 i.med1
  let v2 := valid i.lp2 i.as2 i.med2
  let e1 := emerg i.em1 i.med1
  let e2 := emerg i.em2 i.med2
  let cm := compareMed i.mode i.sameAs
  when v1 (fact "valid1") ++
  when v2 (fact "valid2") ++
  when (v1 && v2) (fact "both_valid") ++
  when (deadZone i.as1 i.med1) (fact "dead1") ++
  when (deadZone i.as2 i.med2) (fact "dead2") ++
  when e1 (fact "emerg1") ++
  when e2 (fact "emerg2") ++
  when (e1 == e2) (fact "emerg_same") ++
  when (i.lp1 > i.lp2) (fact "lp1_higher") ++
  when (i.lp2 > i.lp1) (fact "lp2_higher") ++
  when (i.lp1 == i.lp2) (fact "lp_equal") ++
  when (i.as1 < i.as2) (fact "as1_shorter") ++
  when (i.as2 < i.as1) (fact "as2_shorter") ++
  when (i.as1 == i.as2) (fact "as_equal") ++
  when (i.o1 < i.o2) (fact "origin1_better") ++
  when (i.o2 < i.o1) (fact "origin2_better") ++
  when (i.o1 == i.o2) (fact "origin_equal") ++
  when cm (fact "med_compared") ++
  when (i.med1 < i.med2) (fact "med1_lower") ++
  when (i.med2 < i.med1) (fact "med2_lower") ++
  when (i.med1 == i.med2) (fact "med_equal")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

/-- Body prefix shared by the rules that run after the emergency step. -/
def pre : List Atom := [atom "both_valid", atom "emerg_same"]

def rules : List Rule := [
  { name := "line 94: neither route valid, tie", head := atom "tie", body := [],
    neg := [atom "valid1", atom "valid2"] },
  { name := "line 96: route 1 invalid, route 2 wins", head := atom "route2", body := [atom "valid2"],
    neg := [atom "valid1"] },
  { name := "line 98: route 2 invalid, route 1 wins", head := atom "route1", body := [atom "valid1"],
    neg := [atom "valid2"] },
  { name := "line 107: route 1 emergency override", head := atom "route1",
    body := [atom "both_valid", atom "emerg1"], neg := [atom "emerg2"] },
  { name := "line 109: route 2 emergency override", head := atom "route2",
    body := [atom "both_valid", atom "emerg2"], neg := [atom "emerg1"] },
  { name := "line 113: route 1 higher local_pref", head := atom "route1",
    body := pre ++ [atom "lp1_higher"] },
  { name := "line 115: route 2 higher local_pref", head := atom "route2",
    body := pre ++ [atom "lp2_higher"] },
  { name := "line 119: route 1 shorter AS path", head := atom "route1",
    body := pre ++ [atom "lp_equal", atom "as1_shorter"] },
  { name := "line 121: route 2 shorter AS path", head := atom "route2",
    body := pre ++ [atom "lp_equal", atom "as2_shorter"] },
  { name := "line 128: route 1 better origin", head := atom "route1",
    body := pre ++ [atom "lp_equal", atom "as_equal", atom "origin1_better"] },
  { name := "line 130: route 2 better origin", head := atom "route2",
    body := pre ++ [atom "lp_equal", atom "as_equal", atom "origin2_better"] },
  { name := "line 137: route 1 lower MED", head := atom "route1",
    body := pre ++ [atom "lp_equal", atom "as_equal", atom "origin_equal", atom "med_compared", atom "med1_lower"] },
  { name := "line 139: route 2 lower MED", head := atom "route2",
    body := pre ++ [atom "lp_equal", atom "as_equal", atom "origin_equal", atom "med_compared", atom "med2_lower"] },
  { name := "line 141: all equal, MED compared but equal, tie", head := atom "tie",
    body := pre ++ [atom "lp_equal", atom "as_equal", atom "origin_equal", atom "med_compared", atom "med_equal"] },
  { name := "line 141: all equal, MED not compared in this mode, tie", head := atom "tie",
    body := pre ++ [atom "lp_equal", atom "as_equal", atom "origin_equal"], neg := [atom "med_compared"] }
]

def templates : Templates := [
  ("valid1", "route 1 is valid (local_pref >= 50, AS path <= 255, not in the dead zone)"),
  ("valid2", "route 2 is valid (local_pref >= 50, AS path <= 255, not in the dead zone)"),
  ("both_valid", "both routes are valid"),
  ("dead1", "route 1 is in the dead zone (AS path 250-254, MED 95-105)"),
  ("dead2", "route 2 is in the dead zone (AS path 250-254, MED 95-105)"),
  ("emerg1", "route 1's emergency override is active (flag set and MED < 100)"),
  ("emerg2", "route 2's emergency override is active (flag set and MED < 100)"),
  ("emerg_same", "both or neither route has an active emergency override"),
  ("lp1_higher", "route 1 has the higher local_pref"), ("lp2_higher", "route 2 has the higher local_pref"),
  ("lp_equal", "local_pref is equal"),
  ("as1_shorter", "route 1 has the shorter AS path"), ("as2_shorter", "route 2 has the shorter AS path"),
  ("as_equal", "AS path length is equal"),
  ("origin1_better", "route 1 has the better origin"), ("origin2_better", "route 2 has the better origin"),
  ("origin_equal", "origin is equal"),
  ("med_compared", "MED is compared in this mode (always, or only-same-AS with same AS)"),
  ("med1_lower", "route 1 has the lower MED"), ("med2_lower", "route 2 has the lower MED"),
  ("med_equal", "MED is equal"),
  ("route1", "route 1 is selected"), ("route2", "route 2 is selected"), ("tie", "the result is a tie")]

def model : SpecModel := { encode, rules, templates, decisions := ["route1", "route2", "tie"] }

/-- The same function, written directly, to check the rules against. -/
def direct (i : Input) : String :=
  let v1 := valid i.lp1 i.as1 i.med1
  let v2 := valid i.lp2 i.as2 i.med2
  if !v1 && !v2 then "tie"
  else if !v1 then "route2"
  else if !v2 then "route1"
  else
    let e1 := emerg i.em1 i.med1
    let e2 := emerg i.em2 i.med2
    if e1 && !e2 then "route1"
    else if e2 && !e1 then "route2"
    else if i.lp1 > i.lp2 then "route1"
    else if i.lp2 > i.lp1 then "route2"
    else if i.as1 < i.as2 then "route1"
    else if i.as2 < i.as1 then "route2"
    else if i.o1 < i.o2 then "route1"
    else if i.o2 < i.o1 then "route2"
    else if compareMed i.mode i.sameAs then
      (if i.med1 < i.med2 then "route1" else if i.med2 < i.med1 then "route2" else "tie")
    else "tie"

/-! ## Proofs -/

/-- Q3: a route in the dead zone is never selected (route 1). -/
theorem dead1_never_selected (i : Input) (h : deadZone i.as1 i.med1 = true) : direct i ≠ "route1" := by
  have hv : valid i.lp1 i.as1 i.med1 = false := by simp [valid, h]
  unfold direct
  generalize valid i.lp2 i.as2 i.med2 = v
  simp only [hv]
  cases v <;> simp

/-- Q3: a route in the dead zone is never selected (route 2). -/
theorem dead2_never_selected (i : Input) (h : deadZone i.as2 i.med2 = true) : direct i ≠ "route2" := by
  have hv : valid i.lp2 i.as2 i.med2 = false := by simp [valid, h]
  unfold direct
  generalize valid i.lp1 i.as1 i.med1 = v
  simp only [hv]
  cases v <;> simp

/-- Q3 (stronger): if a dead-zone route is in the pair, the other route wins when valid
and the result is a tie only when the other is invalid too. -/
theorem dead1_other_wins_or_tie (i : Input) (h : deadZone i.as1 i.med1 = true) :
    direct i = (if valid i.lp2 i.as2 i.med2 then "route2" else "tie") := by
  have hv : valid i.lp1 i.as1 i.med1 = false := by simp [valid, h]
  unfold direct
  simp only [hv]
  cases valid i.lp2 i.as2 i.med2 <;> simp

/-- Dead zone is only ever entered with MED in 95..105, so the emergency override
(MED < 100) cannot rescue a dead-zone route with MED 95..99. -/
theorem dead_emergency_no_rescue (i : Input) (h : deadZone i.as1 i.med1 = true) (_he : i.em1 = true) :
    direct i ≠ "route1" := dead1_never_selected i h

/-- Q2 (only if): route 1 wins with a strictly lower local_pref exactly when it is valid and
either route 2 is invalid, or route 1's emergency override is active and route 2's is not. -/
theorem lower_lp_wins_iff (i : Input) (hlt : i.lp1 < i.lp2) :
    direct i = "route1" ↔
      (valid i.lp1 i.as1 i.med1 = true ∧
        (valid i.lp2 i.as2 i.med2 = false ∨
          (emerg i.em1 i.med1 = true ∧ emerg i.em2 i.med2 = false))) := by
  have h1 : ¬ i.lp1 > i.lp2 := by omega
  unfold direct
  generalize valid i.lp1 i.as1 i.med1 = v1
  generalize valid i.lp2 i.as2 i.med2 = v2
  generalize emerg i.em1 i.med1 = e1
  generalize emerg i.em2 i.med2 = e2
  generalize compareMed i.mode i.sameAs = c
  cases v1 <;> cases v2 <;> cases e1 <;> cases e2 <;> cases c <;> simp [h1, hlt] <;> split <;> simp_all <;> omega

/-- Q2, mirror: route 2 wins with a strictly lower local_pref. -/
theorem lower_lp_wins_iff_2 (i : Input) (hlt : i.lp2 < i.lp1) :
    direct i = "route2" ↔
      (valid i.lp2 i.as2 i.med2 = true ∧
        (valid i.lp1 i.as1 i.med1 = false ∨
          (emerg i.em2 i.med2 = true ∧ emerg i.em1 i.med1 = false))) := by
  have h1 : ¬ i.lp2 > i.lp1 := by omega
  unfold direct
  generalize valid i.lp1 i.as1 i.med1 = v1
  generalize valid i.lp2 i.as2 i.med2 = v2
  generalize emerg i.em1 i.med1 = e1
  generalize emerg i.em2 i.med2 = e2
  generalize compareMed i.mode i.sameAs = c
  cases v1 <;> cases v2 <;> cases e1 <;> cases e2 <;> cases c <;> simp [h1, hlt] <;> split <;> simp_all <;> omega

/-- Q2: among two valid routes with no emergency difference, higher local_pref always wins. -/
theorem valid_no_emerg_higher_lp_wins (i : Input) (hv1 : valid i.lp1 i.as1 i.med1 = true)
    (hv2 : valid i.lp2 i.as2 i.med2 = true) (he : emerg i.em1 i.med1 = emerg i.em2 i.med2)
    (hlt : i.lp1 < i.lp2) : direct i = "route2" := by
  have h1 : ¬ i.lp1 > i.lp2 := by omega
  unfold direct
  simp only [hv1, hv2, ← he]
  have h2 : ¬ i.lp2 < i.lp1 := by omega
  cases emerg i.em1 i.med1 <;> simp [h2, hlt]
