import SpecKit

/-!
# maritime_vessel_traffic: determine_lane_entry as rules

Python being modelled (model.py): dead zone -> DELAYED; emergency override -> APPROVED;
otherwise five conditions are counted: score >= 3 APPROVED, == 2 DELAYED, else DENIED.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive VT | cargo | passenger | emergency | military deriving Repr, DecidableEq, Inhabited
inductive Wx | clear | fog | storm deriving Repr, DecidableEq, Inhabited

structure Input where
  vt : VT
  speed : Int
  priority : Int
  fuel : Int
  count : Int
  maxCap : Int
  limit : Int
  wx : Wx
  vis : Int
deriving Repr, Inhabited

def VT.ofStr : String → Except String VT
  | "cargo" => pure .cargo | "passenger" => pure .passenger
  | "emergency" => pure .emergency | "military" => pure .military
  | s => throw s!"unknown vessel_type {s}"
def VT.toStr : VT → String
  | .cargo => "cargo" | .passenger => "passenger" | .emergency => "emergency" | .military => "military"
def Wx.ofStr : String → Except String Wx
  | "clear" => pure .clear | "fog" => pure .fog | "storm" => pure .storm
  | s => throw s!"unknown weather {s}"
def Wx.toStr : Wx → String
  | .clear => "clear" | .fog => "fog" | .storm => "storm"

def Input.ofJson (j : Json) : Except String Input := do
  pure { vt := ← VT.ofStr (← getStr j "vessel_type"), speed := ← getInt j "vessel_speed",
         priority := ← getInt j "vessel_priority", fuel := ← getInt j "fuel_level",
         count := ← getInt j "current_vessel_count", maxCap := ← getInt j "max_capacity",
         limit := ← getInt j "speed_limit", wx := ← Wx.ofStr (← getStr j "weather"),
         vis := ← getInt j "visibility" }

def Input.toJson (i : Input) : Json := Json.mkObj [
  ("vessel_type", i.vt.toStr), ("vessel_speed", i.speed), ("vessel_priority", i.priority),
  ("fuel_level", i.fuel), ("current_vessel_count", i.count), ("max_capacity", i.maxCap),
  ("speed_limit", i.limit), ("weather", i.wx.toStr), ("visibility", i.vis)]

def wxReduction : Wx → Int | .clear => 0 | .fog => 1 | .storm => 2
/-- Python `(base*p)//100`; floor division by a positive number equals Lean's `/`. -/
def wxLimit (w : Wx) (b : Int) : Int :=
  match w with | .clear => b | .fog => (b * 60) / 100 | .storm => (b * 40) / 100
def vtScore : VT → Int | .emergency => 4 | .military => 3 | .passenger => 2 | .cargo => 1

def deadZone (i : Input) : Bool := i.wx == .fog && 450 ≤ i.vis && i.vis ≤ 550
def override (i : Input) : Bool := i.vt == .emergency && i.vis > 200
def capOk (i : Input) : Bool := i.count < i.maxCap - wxReduction i.wx
def speedOk (i : Input) : Bool := i.speed ≤ wxLimit i.wx i.limit
def prioOk (i : Input) : Bool := i.priority ≥ vtScore i.vt
def fuelOk (i : Input) : Bool := i.fuel ≥ 30
def spaceOk (i : Input) : Bool := i.vis ≥ 500
def score (i : Input) : Nat :=
  (if capOk i then 1 else 0) + (if speedOk i then 1 else 0) + (if prioOk i then 1 else 0) +
  (if fuelOk i then 1 else 0) + (if spaceOk i then 1 else 0)

def facts (i : Input) : List Fact :=
  when (deadZone i) (fact "dead_zone") ++
  when (override i) (fact "emergency_override") ++
  when (capOk i) (fact "capacity_ok") ++
  when (speedOk i) (fact "speed_ok") ++
  when (prioOk i) (fact "priority_ok") ++
  when (fuelOk i) (fact "fuel_ok") ++
  when (spaceOk i) (fact "spacing_ok") ++
  when (score i ≥ 3) (fact "score_3_or_more") ++
  when (score i == 2) (fact "score_2") ++
  when (score i < 2) (fact "score_below_2")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 'dead zone': fog with 450-550 m delays", head := atom "delayed", body := [atom "dead_zone"] },
  { name := "line 'emergency override': emergency vessel above 200 m approved", head := atom "approved",
    body := [atom "emergency_override"], neg := [atom "dead_zone"] },
  { name := "line 'score >= 3': quorum approves", head := atom "approved", body := [atom "score_3_or_more"],
    neg := [atom "dead_zone", atom "emergency_override"] },
  { name := "line 'score >= 2': borderline delays", head := atom "delayed", body := [atom "score_2"],
    neg := [atom "dead_zone", atom "emergency_override"] },
  { name := "line 'else': score below 2 denies", head := atom "denied", body := [atom "score_below_2"],
    neg := [atom "dead_zone", atom "emergency_override"] }
]

def templates : Templates := [
  ("dead_zone", "weather is fog and visibility is 450-550 m"),
  ("emergency_override", "an emergency vessel with visibility over 200 m"),
  ("capacity_ok", "count is below max capacity minus the weather reduction"),
  ("speed_ok", "speed is within the weather-adjusted limit"),
  ("priority_ok", "vessel priority is at least the type's score"),
  ("fuel_ok", "fuel is at least 30"), ("spacing_ok", "visibility is at least 500 m"),
  ("score_3_or_more", "at least 3 of the 5 conditions hold"), ("score_2", "exactly 2 of the 5 conditions hold"),
  ("score_below_2", "fewer than 2 of the 5 conditions hold"),
  ("approved", "entry is approved"), ("delayed", "entry is delayed"), ("denied", "entry is denied")]

def model : SpecModel := { encode, rules, templates, decisions := ["approved", "delayed", "denied"] }

/-- The same function, written directly (mirrors the Python line by line). -/
def direct (i : Input) : String :=
  if deadZone i then "delayed"
  else if override i then "approved"
  else if score i ≥ 3 then "approved"
  else if score i ≥ 2 then "delayed"
  else "denied"

/-! ## Q3: the dead zone never approves. -/
theorem dead_zone_never_approved (i : Input) (h : deadZone i = true) : direct i = "delayed" := by
  unfold direct; simp [h]

/-- ... and not just "not approved": every input in the dead zone is delayed, whatever the vessel. -/
theorem dead_zone_any_vessel (i : Input) (h : i.wx = .fog ∧ 450 ≤ i.vis ∧ i.vis ≤ 550) :
    direct i ≠ "approved" := by
  have : deadZone i = true := by simp [deadZone, h.1, h.2.1, h.2.2]
  unfold direct; simp [this]

/-- Approval inside fog is only possible outside the dead zone. -/
theorem approved_in_fog_means_outside_dead_zone (i : Input) (h : i.wx = .fog) (a : direct i = "approved") :
    i.vis < 450 ∨ i.vis > 550 := by
  rcases Int.lt_or_le i.vis 450 with h1 | h1
  · exact Or.inl h1
  rcases Int.lt_or_le 550 i.vis with h2 | h2
  · exact Or.inr h2
  have : deadZone i = true := by simp [deadZone, h]; omega
  unfold direct at a; simp [this] at a

/-! ## Q2: cargo in a storm at the reduced capacity limit (count >= max - 2, so capacity_ok fails). -/
theorem cargo_storm_at_limit_approved_iff (i : Input) (hv : i.vt = .cargo) (hw : i.wx = .storm)
    (hc : i.count ≥ i.maxCap - 2) :
    direct i = "approved" ↔
      (3 ≤ (if speedOk i then 1 else 0) + (if prioOk i then 1 else 0) + (if fuelOk i then 1 else 0) + (if spaceOk i then 1 else 0)) := by
  have hdz : deadZone i = false := by simp [deadZone, hw]
  have hov : override i = false := by simp [override, hv]
  have hcap : capOk i = false := by simp [capOk, hw, wxReduction]; omega
  unfold direct score
  simp only [hdz, hov, hcap]
  cases speedOk i <;> cases prioOk i <;> cases fuelOk i <;> cases spaceOk i <;> simp

/-- Spelled out: speed <= 40% of limit, priority >= 1 and fuel >= 30 are enough on their own. -/
theorem cargo_storm_at_limit_concrete (i : Input) (hv : i.vt = .cargo) (hw : i.wx = .storm)
    (hc : i.count ≥ i.maxCap - 2) (hs : i.speed ≤ (i.limit * 40) / 100) (hp : i.priority ≥ 1)
    (hf : i.fuel ≥ 30) : direct i = "approved" := by
  have hsp : speedOk i = true := by simp [speedOk, hw, wxLimit]; omega
  have hpr : prioOk i = true := by simp [prioOk, hv, vtScore]; omega
  have hfu : fuelOk i = true := by simp [fuelOk]; omega
  rw [cargo_storm_at_limit_approved_iff i hv hw hc]
  simp [hsp, hpr, hfu]

/-- With speed and priority both failing, a cargo vessel at the limit is never approved
(at most fuel + visibility = 2 conditions). -/
theorem cargo_storm_at_limit_two_of_four_not_approved (i : Input) (hv : i.vt = .cargo) (hw : i.wx = .storm)
    (hc : i.count ≥ i.maxCap - 2) (hs : ¬ i.speed ≤ (i.limit * 40) / 100) (hp : ¬ i.priority ≥ 1) :
    direct i ≠ "approved" := by
  have hsp : speedOk i = false := by simp [speedOk, hw, wxLimit]; omega
  have hpr : prioOk i = false := by simp [prioOk, hv, vtScore]; omega
  intro h
  rw [cargo_storm_at_limit_approved_iff i hv hw hc] at h
  revert h
  simp [hsp, hpr]
  cases fuelOk i <;> cases spaceOk i <;> simp
