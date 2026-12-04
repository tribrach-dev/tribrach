import SpecKit

/-!
# Dynamic cross-docking: `determine_routing_decision` as rules

Python it models: see ../model.py (`determine_routing_decision` and helpers).
Order of the code's branches:
 1. dead zone (PartiallyOccupied, volume 58..62)      -> rejected, routing_valid = False
 2. dock/product temperature incompatible              -> rejected, valid
 3. dock in Maintenance                                -> approved iff emergency_bypass
 4. otherwise                                          -> approved iff capacity_ok or emergency_bypass
 approved: dock id from (dock temp, dock status) map (0 for Maintenance/FullyOccupied),
 requires_emergency_override = needs_override (quorum 3 of 4), handling time as computed.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive PT | standard | fragile | hazardous | perishable | highValue
  deriving Repr, DecidableEq, Inhabited
inductive TZ | ambient | refrigerated | frozen
  deriving Repr, DecidableEq, Inhabited
inductive PL | normal | high | emergency
  deriving Repr, DecidableEq, Inhabited
inductive DS | available | partOcc | full | maintenance
  deriving Repr, DecidableEq, Inhabited

def PT.parse : String → Except String PT
  | "Standard" => pure .standard | "Fragile" => pure .fragile | "Hazardous" => pure .hazardous
  | "Perishable" => pure .perishable | "HighValue" => pure .highValue
  | s => throw s!"bad product_type {s}"
def TZ.parse : String → Except String TZ
  | "Ambient" => pure .ambient | "Refrigerated" => pure .refrigerated | "Frozen" => pure .frozen
  | s => throw s!"bad temp zone {s}"
def PL.parse : String → Except String PL
  | "Normal" => pure .normal | "High" => pure .high | "Emergency" => pure .emergency
  | s => throw s!"bad priority {s}"
def DS.parse : String → Except String DS
  | "Available" => pure .available | "PartiallyOccupied" => pure .partOcc
  | "FullyOccupied" => pure .full | "Maintenance" => pure .maintenance
  | s => throw s!"bad dock status {s}"

def PT.str : PT → String
  | .standard => "Standard" | .fragile => "Fragile" | .hazardous => "Hazardous"
  | .perishable => "Perishable" | .highValue => "HighValue"
def TZ.str : TZ → String
  | .ambient => "Ambient" | .refrigerated => "Refrigerated" | .frozen => "Frozen"
def PL.str : PL → String
  | .normal => "Normal" | .high => "High" | .emergency => "Emergency"
def DS.str : DS → String
  | .available => "Available" | .partOcc => "PartiallyOccupied"
  | .full => "FullyOccupied" | .maintenance => "Maintenance"

structure Input where
  ptype : PT
  ptemp : TZ
  volume : Int
  prio : PL
  dtemp : TZ
  dstatus : DS
  deadline : Int
  value : Int
  distance : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { ptype := ← PT.parse (← getStr j "product_type")
         ptemp := ← TZ.parse (← getStr j "product_temp_zone")
         volume := ← getInt j "product_volume"
         prio := ← PL.parse (← getStr j "priority")
         dtemp := ← TZ.parse (← getStr j "dock_temp_zone")
         dstatus := ← DS.parse (← getStr j "dock_status")
         deadline := ← getInt j "time_to_deadline"
         value := ← getInt j "product_value"
         distance := ← getInt j "dock_distance" }

def Input.toJson (i : Input) : Json := Json.mkObj [
  ("product_type", i.ptype.str), ("product_temp_zone", i.ptemp.str), ("product_volume", i.volume),
  ("priority", i.prio.str), ("dock_temp_zone", i.dtemp.str), ("dock_status", i.dstatus.str),
  ("time_to_deadline", i.deadline), ("product_value", i.value), ("dock_distance", i.distance)]

/-! ## Helpers, as in the Python -/

def baseTime : PT → Int
  | .standard => 15 | .fragile => 30 | .hazardous => 45 | .perishable => 20 | .highValue => 25
def tempMult : TZ → Int
  | .ambient => 1 | .refrigerated => 2 | .frozen => 3
def capLimit : DS → Int
  | .available => 100 | .partOcc => 60 | .full => 0 | .maintenance => 0
def prioAdj : PL → Int
  | .normal => 0 | .high => -10 | .emergency => -30

def tempCompat (d p : TZ) : Bool :=
  d == p || (d == .refrigerated && p == .ambient) || (d == .frozen && (p == .refrigerated || p == .ambient))

/-- Python `//` on non-negative numbers is `Int.ediv`/`/`; products here are positive. -/
def handlingTime (t : PT) (z : TZ) (p : PL) : Int :=
  let adj := baseTime t * tempMult z
  match p with
  | .emergency => if t == .hazardous then adj else (adj * 7) / 10
  | .high => (adj * 9) / 10
  | .normal => adj

def capacityOk (v : Int) (s : DS) (p : PL) : Bool := v ≤ capLimit s + prioAdj p
def deadZone (v : Int) (s : DS) : Bool := s == .partOcc && 58 ≤ v && v ≤ 62

def needsOverride (p : PL) (dl val dist : Int) : Bool :=
  let n := (if p == .emergency then 1 else 0) + (if dl < 30 then 1 else 0) +
           (if val > 10000 then 1 else 0) + (if dist > 100 then 1 else 0)
  decide (n ≥ 3)

def dockId (z : TZ) (s : DS) : Nat :=
  match z, s with
  | .ambient, .available => 1 | .ambient, .partOcc => 2
  | .refrigerated, .available => 3 | .refrigerated, .partOcc => 4
  | .frozen, .available => 5 | .frozen, .partOcc => 6
  | _, _ => 0

/-! ## Direct version -/

structure Out where
  approved : Bool
  dock : Nat
  override : Bool
  time : Int
  valid : Bool
deriving Repr, DecidableEq

def direct (i : Input) : Out :=
  if deadZone i.volume i.dstatus then ⟨false, 0, false, 0, false⟩
  else if !tempCompat i.dtemp i.ptemp then ⟨false, 0, false, 0, true⟩
  else
    let cap := capacityOk i.volume i.dstatus i.prio
    let needs := needsOverride i.prio i.deadline i.value i.distance
    let bypass := i.prio == .emergency && needs
    let can := if i.dstatus == .maintenance then bypass else (cap || bypass)
    if can then ⟨true, dockId i.dtemp i.dstatus, needs, handlingTime i.ptype i.ptemp i.prio, true⟩
    else ⟨false, 0, false, 0, true⟩

/-! ## Facts and rules -/

def facts (i : Input) : List Fact :=
  let cap := capacityOk i.volume i.dstatus i.prio
  let needs := needsOverride i.prio i.deadline i.value i.distance
  let bypass := i.prio == .emergency && needs
  when (deadZone i.volume i.dstatus) (fact "dead_zone") ++
  when (!tempCompat i.dtemp i.ptemp) (fact "temp_incompatible") ++
  when (i.dstatus == .maintenance) (fact "maintenance") ++
  when cap (fact "capacity_ok") ++
  when (i.prio == .emergency) (fact "emergency") ++
  when (i.deadline < 30) (fact "deadline_under_30") ++
  when (i.value > 10000) (fact "value_over_10000") ++
  when (i.distance > 100) (fact "distance_over_100") ++
  when needs (fact "needs_override") ++
  when bypass (fact "emergency_bypass") ++
  when (i.ptype == .hazardous) (fact "hazardous") ++
  [fact "dock_is" [toString (dockId i.dtemp i.dstatus)],
   fact "time_is" [toString (handlingTime i.ptype i.ptemp i.prio)]]

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 1: dead zone is rejected as invalid", head := atom "rejected", body := [atom "dead_zone"] },
  { name := "line 1: dead zone is rejected as invalid", head := atom "invalid", body := [atom "dead_zone"] },
  { name := "line 2: temperature incompatible is rejected", head := atom "rejected", body := [atom "temp_incompatible"],
    neg := [atom "dead_zone"] },
  { name := "line 3: maintenance dock with emergency bypass is approved", head := atom "approved",
    body := [atom "maintenance", atom "emergency_bypass"], neg := [atom "dead_zone", atom "temp_incompatible"] },
  { name := "line 4: maintenance dock without bypass is rejected", head := atom "rejected", body := [atom "maintenance"],
    neg := [atom "dead_zone", atom "temp_incompatible", atom "emergency_bypass"] },
  { name := "line 5: capacity fits", head := atom "approved", body := [atom "capacity_ok"],
    neg := [atom "dead_zone", atom "temp_incompatible", atom "maintenance"] },
  { name := "line 5: emergency bypass overrides capacity", head := atom "approved", body := [atom "emergency_bypass"],
    neg := [atom "dead_zone", atom "temp_incompatible", atom "maintenance"] },
  { name := "line 6: no capacity and no bypass is rejected", head := atom "rejected", body := [],
    neg := [atom "dead_zone", atom "temp_incompatible", atom "maintenance", atom "capacity_ok", atom "emergency_bypass"] },
  { name := "line 5: approved carries the override flag", head := atom "override",
    body := [atom "approved", atom "needs_override"] },
  { name := "line 5: approved carries the dock id", head := atom "dock" [v "d"],
    body := [atom "approved", atom "dock_is" [v "d"]] },
  { name := "line 5: approved carries the handling time", head := atom "handling_time" [v "t"],
    body := [atom "approved", atom "time_is" [v "t"]] }
]

def templates : Templates := [
  ("dead_zone", "PartiallyOccupied dock and volume 58..62"),
  ("temp_incompatible", "dock temperature zone cannot hold the product"),
  ("maintenance", "the dock is in Maintenance"),
  ("capacity_ok", "volume fits the dock capacity after the priority adjustment"),
  ("emergency", "priority is Emergency"),
  ("deadline_under_30", "time to deadline is under 30"),
  ("value_over_10000", "product value is over 10000"),
  ("distance_over_100", "dock distance is over 100"),
  ("needs_override", "at least 3 of the 4 override factors hold"),
  ("emergency_bypass", "priority is Emergency and the override quorum holds"),
  ("hazardous", "the product is Hazardous"),
  ("dock_is", "the dock id would be"), ("time_is", "the handling time would be"),
  ("approved", "the route is approved"), ("rejected", "the route is rejected"),
  ("invalid", "routing_valid is False"),
  ("override", "requires_emergency_override is True"),
  ("dock", "assigned dock id"), ("handling_time", "estimated handling time")]

def model : SpecModel where
  encode := encode
  rules := rules
  templates := templates
  decisions := ["approved", "rejected", "invalid", "override", "dock", "handling_time"]

/-! ## Theorems (every input) -/

theorem approved_in_maintenance_iff (i : Input) (hm : i.dstatus = DS.maintenance) :
    (direct i).approved = true ↔
      (tempCompat i.dtemp i.ptemp = true ∧ i.prio = PL.emergency ∧
        needsOverride i.prio i.deadline i.value i.distance = true) := by
  obtain ⟨t, pt, v, p, dt, ds, dl, val, dist⟩ := i
  simp only at hm
  subst hm
  cases p <;> simp [direct, deadZone] <;> split <;> (try split) <;> simp_all

/-- The safety property: a Hazardous product routed to a Maintenance dock always has the override flag. -/
theorem hazardous_maintenance_has_override (i : Input)
    (hz : i.ptype = PT.hazardous) (hm : i.dstatus = DS.maintenance) (ha : (direct i).approved = true) :
    (direct i).override = true := by
  obtain ⟨t, pt, v, p, dt, ds, dl, val, dist⟩ := i
  simp only at hm
  subst hm
  cases p <;> simp [direct, deadZone] at ha ⊢ <;> split <;> (try split) <;> simp_all

/-- Under Emergency priority the quorum needs at least two of the other three factors. -/
theorem emergency_quorum_iff (dl val dist : Int) :
    needsOverride PL.emergency dl val dist = true ↔
      ((dl < 30 ∧ val > 10000) ∨ (dl < 30 ∧ dist > 100) ∨ (val > 10000 ∧ dist > 100)) := by
  unfold needsOverride
  by_cases h1 : dl < 30 <;> by_cases h2 : val > 10000 <;> by_cases h3 : dist > 100 <;> simp [h1, h2, h3]

/-- Without Emergency priority the quorum needs all three of the other factors. -/
theorem non_emergency_quorum_iff (p : PL) (hp : p ≠ PL.emergency) (dl val dist : Int) :
    needsOverride p dl val dist = true ↔ (dl < 30 ∧ val > 10000 ∧ dist > 100) := by
  unfold needsOverride
  by_cases h1 : dl < 30 <;> by_cases h2 : val > 10000 <;> by_cases h3 : dist > 100 <;> simp [h1, h2, h3, hp]

/-- A Hazardous product is approved to a Maintenance dock exactly when the dock's temperature accepts it,
priority is Emergency, and at least two of (deadline < 30, value > 10000, distance > 100) hold. -/
theorem hazardous_maintenance_approved_iff (i : Input)
    (_hz : i.ptype = PT.hazardous) (hm : i.dstatus = DS.maintenance) :
    (direct i).approved = true ↔
      (tempCompat i.dtemp i.ptemp = true ∧ i.prio = PL.emergency ∧
        ((i.deadline < 30 ∧ i.value > 10000) ∨ (i.deadline < 30 ∧ i.distance > 100) ∨
         (i.value > 10000 ∧ i.distance > 100))) := by
  rw [approved_in_maintenance_iff i hm]
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨a, b, ?_⟩
    rw [b] at c
    exact (emergency_quorum_iff _ _ _).1 c
  · rintro ⟨a, b, c⟩
    refine ⟨a, b, ?_⟩
    rw [b]
    exact (emergency_quorum_iff _ _ _).2 c

/-- What such an approval looks like: dock id 0, the override flag set, hazardous time not reduced. -/
theorem hazardous_maintenance_output (i : Input)
    (hz : i.ptype = PT.hazardous) (hm : i.dstatus = DS.maintenance) (ha : (direct i).approved = true) :
    direct i = ⟨true, 0, true, 45 * tempMult i.ptemp, true⟩ := by
  obtain ⟨t, pt, v, p, dt, ds, dl, val, dist⟩ := i
  simp only at hm hz
  subst hm hz
  cases p <;> simp [direct, deadZone] at ha ⊢ <;> split <;> (try split) <;> simp_all [dockId, handlingTime, baseTime]
