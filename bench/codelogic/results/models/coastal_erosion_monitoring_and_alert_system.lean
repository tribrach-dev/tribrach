import SpecKit

/-!
# coastal_erosion_monitoring_and_alert_system: determine_alert

Measurements are `Int` in tenths of a unit (erosion10 = 10 * erosion_rate,
wave10 = 10 * wave_height). Every comparison in the Python is against a whole
number, so a tenths grid has a representative on each side of every boundary
(e.g. 52.05 behaves like 52.1).
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive CT | sandy | rocky | estuary deriving Repr, DecidableEq, Inhabited
inductive SS | active | degraded | failed deriving Repr, DecidableEq, Inhabited

structure Input where
  ct : CT
  erosion10 : Int
  wave10 : Int
  ss : SS
  infra : Bool
deriving Repr, Inhabited

def parseCT : String → Except String CT
  | "Sandy" => pure .sandy | "Rocky" => pure .rocky | "Estuary" => pure .estuary
  | s => throw s!"bad coastal_type {s}"
def parseSS : String → Except String SS
  | "Active" => pure .active | "Degraded" => pure .degraded | "Failed" => pure .failed
  | s => throw s!"bad sensor_status {s}"
def CT.str : CT → String | .sandy => "Sandy" | .rocky => "Rocky" | .estuary => "Estuary"
def SS.str : SS → String | .active => "Active" | .degraded => "Degraded" | .failed => "Failed"

def Input.ofJson (j : Json) : Except String Input := do
  pure { ct := ← parseCT (← getStr j "coastal_type"), erosion10 := ← getInt j "erosion10",
         wave10 := ← getInt j "wave10", ss := ← parseSS (← getStr j "sensor_status"),
         infra := ← getBool j "infrastructure_critical" }

def Input.toJson (i : Input) : Json := Json.mkObj
  [("coastal_type", i.ct.str), ("erosion10", i.erosion10), ("wave10", i.wave10),
   ("sensor_status", i.ss.str), ("infrastructure_critical", i.infra)]

/-- (advisory, warning, critical) thresholds in tenths; emergency is 1500 for all. -/
def thr : CT → Int × Int × Int
  | .sandy => (300, 500, 800)
  | .rocky => (500, 800, 1200)
  | .estuary => (250, 400, 650)

def deadZone (i : Input) : Bool :=
  480 ≤ i.erosion10 && i.erosion10 ≤ 520 && 280 ≤ i.wave10 && i.wave10 ≤ 320

def facts (i : Input) : List Fact :=
  let (a, w, c) := thr i.ct
  when (deadZone i) (fact "dead_zone") ++
  when (i.ss == .failed) (fact "sensor_failed") ++
  when (i.erosion10 ≥ 1500) (fact "band_emergency") ++
  when (c ≤ i.erosion10 && i.erosion10 < 1500) (fact "band_critical") ++
  when (w ≤ i.erosion10 && i.erosion10 < c) (fact "band_warning") ++
  when (a ≤ i.erosion10 && i.erosion10 < w) (fact "band_advisory") ++
  when (i.erosion10 < a) (fact "band_normal") ++
  when (i.wave10 > 250) (fact "wave_high") ++
  when i.infra (fact "infra") ++
  when (!i.infra) (fact "no_infra") ++
  when (i.wave10 ≤ 250) (fact "wave_not_high")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 'dead zone': advisory, no evacuation", head := atom "level_Advisory", body := [atom "dead_zone"] },
  { name := "line 'failed sensor': advisory, no evacuation", head := atom "level_Advisory",
    body := [atom "sensor_failed"], neg := [atom "dead_zone"] },
  { name := "line 'erosion >= emergency': Emergency + evacuate", head := atom "level_Emergency",
    body := [atom "band_emergency"], neg := [atom "dead_zone", atom "sensor_failed"] },
  { name := "line 'erosion >= emergency': Emergency + evacuate", head := atom "evacuate",
    body := [atom "band_emergency"], neg := [atom "dead_zone", atom "sensor_failed"] },
  { name := "line 'critical band, quorum (wave>25)': Critical", head := atom "level_Critical",
    body := [atom "band_critical", atom "wave_high"], neg := [atom "dead_zone", atom "sensor_failed"] },
  { name := "line 'critical band, quorum (infra)': Critical", head := atom "level_Critical",
    body := [atom "band_critical", atom "infra"], neg := [atom "dead_zone", atom "sensor_failed"] },
  { name := "line 'critical band, quorum': evacuate = infrastructure_critical", head := atom "evacuate",
    body := [atom "band_critical", atom "infra"], neg := [atom "dead_zone", atom "sensor_failed"] },
  { name := "line 'critical band, no quorum': Warning", head := atom "level_Warning",
    body := [atom "band_critical", atom "wave_not_high", atom "no_infra"], neg := [atom "dead_zone", atom "sensor_failed"] },
  { name := "line 'erosion >= warning': Warning", head := atom "level_Warning",
    body := [atom "band_warning"], neg := [atom "dead_zone", atom "sensor_failed"] },
  { name := "line 'erosion >= advisory': Advisory", head := atom "level_Advisory",
    body := [atom "band_advisory"], neg := [atom "dead_zone", atom "sensor_failed"] },
  { name := "line 'otherwise': Normal", head := atom "level_Normal",
    body := [atom "band_normal"], neg := [atom "dead_zone", atom "sensor_failed"] }
]

def templates : Templates := [("dead_zone", "erosion 48-52 and wave 28-32 (dead zone)"),
  ("sensor_failed", "sensors have failed"), ("band_emergency", "erosion >= 150"),
  ("band_critical", "erosion at/above the critical threshold but below 150"),
  ("band_warning", "erosion in the warning band"), ("band_advisory", "erosion in the advisory band"),
  ("band_normal", "erosion below the advisory threshold"), ("wave_high", "wave height > 25"),
  ("wave_not_high", "wave height <= 25"), ("infra", "infrastructure is critical"),
  ("no_infra", "infrastructure is not critical"),
  ("level_Normal", "level Normal"), ("level_Advisory", "level Advisory"), ("level_Warning", "level Warning"),
  ("level_Critical", "level Critical"), ("level_Emergency", "level Emergency"),
  ("evacuate", "evacuate = true")]

def model : SpecModel := { encode, rules, templates, decisions := ["level_Normal", "level_Advisory", "level_Warning", "level_Critical", "level_Emergency", "evacuate"] }

inductive Lvl | normal | advisory | warning | critical | emergency deriving Repr, DecidableEq

/-- The same function, written directly, to check the rules against and to prove with. -/
def direct (i : Input) : Lvl × Bool :=
  let (a, w, c) := thr i.ct
  if deadZone i then (.advisory, false)
  else if i.ss == .failed then (.advisory, false)
  else if i.erosion10 ≥ 1500 then (.emergency, true)
  else if i.erosion10 ≥ c then
    (if i.wave10 > 250 || i.infra then (.critical, i.infra) else (.warning, false))
  else if i.erosion10 ≥ w then (.warning, false)
  else if i.erosion10 ≥ a then (.advisory, false)
  else (.normal, false)

/-- Safety: a failed sensor never produces Emergency. -/
theorem failed_never_emergency (i : Input) (h : i.ss = .failed) : (direct i).1 ≠ .emergency := by
  unfold direct
  simp [h]

theorem failed_no_evacuation (i : Input) (h : i.ss = .failed) : (direct i).2 = false := by
  unfold direct
  simp [h]

/-- Evacuation happens exactly when: not dead zone, sensor not failed, and
(erosion ≥ 150, or erosion at/above the critical threshold with infrastructure critical). -/
theorem evacuate_iff (i : Input) :
    (direct i).2 = true ↔ (deadZone i = false ∧ i.ss ≠ .failed ∧
      (i.erosion10 ≥ 1500 ∨ (i.erosion10 ≥ (thr i.ct).2.2 ∧ i.infra = true))) := by
  cases h : i.ct <;> cases hs : i.ss <;> unfold direct <;> simp [h, hs, thr] <;>
    (repeat' split) <;> simp_all <;> omega

/-- Emergency iff not dead zone, not failed, erosion ≥ 150 (any type, any wave, any infra). -/
theorem emergency_iff (i : Input) :
    (direct i).1 = .emergency ↔ (deadZone i = false ∧ i.ss ≠ .failed ∧ i.erosion10 ≥ 1500) := by
  cases h : i.ct <;> cases hs : i.ss <;> unfold direct <;> simp [h, hs, thr] <;>
    (repeat' split) <;> simp_all <;> omega
