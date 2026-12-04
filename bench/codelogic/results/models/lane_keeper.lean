import SpecKit

/-!
# lane_keeper: `determine_lane_keeping_control` as rules

The Python is in `../model.py`. Every condition the code tests is computed in
`facts`; each `return`/branch that decides something is a rule named after
the code it comes from. Note the code has only three modes (FullAutonomous,
AssistedDriving, ManualOverride): there is no EmergencyBraking mode.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  camDeg : Bool      -- camera_status == Degraded
  lidDeg : Bool      -- lidar_status == Degraded
  rain : Bool        -- weather == Rain
  time : Int         -- time_of_day
  obstacle : Int     -- obstacle_distance (m)
  speed : Int        -- km/h
  lane : Int         -- lane_offset (cm)
  interv : Int       -- driver_intervention_time (s)
deriving Repr, Inhabited

def getStatus (j : Json) (k : String) : Except String Bool := do
  match ← getStr j k with
  | "Active" => pure false
  | "Degraded" => pure true
  | s => throw s!"{k}: expected Active or Degraded, got {s}"

def Input.ofJson (j : Json) : Except String Input := do
  let w ← getStr j "weather"
  let rain ← match w with
    | "Clear" => pure false
    | "Rain" => pure true
    | s => throw s!"weather: expected Clear or Rain, got {s}"
  pure { camDeg := ← getStatus j "camera_status", lidDeg := ← getStatus j "lidar_status", rain,
         time := ← getInt j "time_of_day", obstacle := ← getInt j "obstacle_distance",
         speed := ← getInt j "speed", lane := ← getInt j "lane_offset",
         interv := ← getInt j "driver_intervention_time" }

def Input.toJson (i : Input) : Json := Json.mkObj [
  ("camera_status", if i.camDeg then "Degraded" else "Active"),
  ("lidar_status", if i.lidDeg then "Degraded" else "Active"),
  ("weather", if i.rain then "Rain" else "Clear"),
  ("time_of_day", i.time), ("obstacle_distance", i.obstacle), ("speed", i.speed),
  ("lane_offset", i.lane), ("driver_intervention_time", i.interv)]

/-! ## The code, helper by helper (used by `direct`, the proofs, and the facts) -/

def safeDist (rain : Bool) (speed : Int) : Int :=
  let base : Int := if rain then 15 else 10
  if speed < 40 then base else (base * 13) / 10

def sensorConf (camDeg lidDeg : Bool) : Int :=
  if !camDeg && !lidDeg then 95
  else if !camDeg && lidDeg then 75
  else if camDeg && !lidDeg then 70
  else 40

def visibilityOk (rain : Bool) (time conf : Int) : Bool :=
  if !rain then !((time < 6 || time ≥ 18) && conf < 70) else conf ≥ 75

def closeObstacle (obstacle speed : Int) (rain : Bool) : Bool :=
  obstacle < safeDist rain speed && speed > 15

def needsManual (camDeg lidDeg : Bool) (interv : Int) : Bool :=
  (camDeg && lidDeg) || interv > 15

def deadZone (o s l : Int) : Bool :=
  48 ≤ o && o ≤ 52 && 38 ≤ s && s ≤ 42 && 28 ≤ l && l ≤ 32

def rangeBad (o s l : Int) : Bool :=
  o < 5 || o > 100 || s < 10 || s > 80 || l < 10 || l > 60

def validState (o s l : Int) : Bool := !(deadZone o s l || rangeBad o s l)

def maxSteering (conf speed : Int) : Int :=
  let sf : Int := if speed < 30 then 100 else if speed < 60 then 80 else 60
  let cf : Int := if conf ≥ 90 then 100 else if conf ≥ 70 then 80 else 60
  (45 * sf * cf) / 10000

/-! ## Facts: every condition the code tests -/

def facts (i : Input) : List Fact :=
  let conf := sensorConf i.camDeg i.lidDeg
  let vis := visibilityOk i.rain i.time conf
  let close := closeObstacle i.obstacle i.speed i.rain
  let needs := needsManual i.camDeg i.lidDeg i.interv
  when (rangeBad i.obstacle i.speed i.lane) (fact "out_of_bounds") ++
  when (deadZone i.obstacle i.speed i.lane) (fact "dead_zone") ++
  when (!validState i.obstacle i.speed i.lane) (fact "invalid_state") ++
  when (conf == 95) (fact "conf_95") ++
  when (conf == 75) (fact "conf_75") ++
  when (conf == 70) (fact "conf_70") ++
  when (conf == 40) (fact "conf_40") ++
  when (conf ≥ 90) (fact "conf_ge90") ++
  when (conf < 90) (fact "conf_lt90") ++
  when (conf < 75) (fact "conf_lt75") ++
  when i.rain (fact "rain") ++
  when (i.time < 6 || i.time ≥ 18) (fact "night") ++
  when (!vis) (fact "visibility_bad") ++
  when close (fact "close_obstacle") ++
  when (i.camDeg && i.lidDeg) (fact "both_degraded") ++
  when (i.interv > 15) (fact "long_intervention") ++
  when (close || needs || !vis) (fact "manual_cond") ++
  when (conf ≥ 90 && i.lane < 25) (fact "full_cond") ++
  when (!(conf ≥ 90 && i.lane < 25)) (fact "not_full_cond") ++
  when (i.lane > 35) (fact "lane_far") ++
  [fact "max_angle_is" [toString (maxSteering conf i.speed)]]

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  -- invalid state: manual, no steering, no alert, confidence 0, angle 0
  { name := "line `if not valid`: out-of-bounds input → manual", head := atom "manual_override", body := [atom "out_of_bounds"] },
  { name := "line `if not valid`: dead zone → manual", head := atom "manual_override", body := [atom "dead_zone"] },
  { name := "line `if not valid`: confidence 0", head := atom "confidence" [c "0"], body := [atom "invalid_state"] },
  { name := "line `if not valid`: max angle 0", head := atom "max_angle" [c "0"], body := [atom "invalid_state"] },
  -- mode
  { name := "mode: close obstacle → manual", head := atom "manual_override", body := [atom "close_obstacle"], neg := [atom "invalid_state"] },
  { name := "mode: both sensors degraded → manual", head := atom "manual_override", body := [atom "both_degraded"], neg := [atom "invalid_state"] },
  { name := "mode: driver intervention > 15 s → manual", head := atom "manual_override", body := [atom "long_intervention"], neg := [atom "invalid_state"] },
  { name := "mode: visibility not acceptable → manual", head := atom "manual_override", body := [atom "visibility_bad"], neg := [atom "invalid_state"] },
  { name := "mode: confidence ≥ 90 and lane offset < 25 → full autonomous", head := atom "full_autonomous", body := [atom "full_cond"],
    neg := [atom "invalid_state", atom "manual_cond"] },
  { name := "mode: otherwise → assisted", head := atom "assisted_driving", body := [atom "not_full_cond"],
    neg := [atom "invalid_state", atom "manual_cond"] },
  -- steering
  { name := "steering: allowed in full autonomous", head := atom "allow_steering", body := [atom "full_autonomous"] },
  { name := "steering: allowed in assisted", head := atom "allow_steering", body := [atom "assisted_driving"] },
  -- alert (valid states only)
  { name := "alert: sensor confidence < 75", head := atom "driver_alert", body := [atom "conf_lt75"], neg := [atom "invalid_state"] },
  { name := "alert: assisted and lane offset > 35", head := atom "driver_alert", body := [atom "assisted_driving", atom "lane_far"] },
  { name := "alert: close obstacle", head := atom "driver_alert", body := [atom "close_obstacle"], neg := [atom "invalid_state"] },
  -- confidence and steering angle (valid states)
  { name := "confidence: both active = 95", head := atom "confidence" [c "95"], body := [atom "conf_95"], neg := [atom "invalid_state"] },
  { name := "confidence: camera active, lidar degraded = 75", head := atom "confidence" [c "75"], body := [atom "conf_75"], neg := [atom "invalid_state"] },
  { name := "confidence: camera degraded, lidar active = 70", head := atom "confidence" [c "70"], body := [atom "conf_70"], neg := [atom "invalid_state"] },
  { name := "confidence: both degraded = 40", head := atom "confidence" [c "40"], body := [atom "conf_40"], neg := [atom "invalid_state"] },
  { name := "max angle: from confidence and speed", head := atom "max_angle" [v "N"], body := [atom "max_angle_is" [v "N"]], neg := [atom "invalid_state"] }
]

def templates : Templates := [
  ("out_of_bounds", "an input is outside its valid range (distance 5-100, speed 10-80, lane offset 10-60)"),
  ("dead_zone", "distance 48-52, speed 38-42 and lane offset 28-32 (ambiguous dead zone)"),
  ("invalid_state", "the state is invalid"),
  ("conf_95", "both sensors active (confidence 95)"), ("conf_75", "camera active, lidar degraded (confidence 75)"),
  ("conf_70", "camera degraded, lidar active (confidence 70)"), ("conf_40", "both sensors degraded (confidence 40)"),
  ("conf_ge90", "sensor confidence is 90 or more"), ("conf_lt90", "sensor confidence is under 90"),
  ("conf_lt75", "sensor confidence is under 75"),
  ("rain", "it is raining"), ("night", "it is night (before 6 or from 18)"),
  ("visibility_bad", "visibility is not acceptable"),
  ("close_obstacle", "the obstacle is closer than the safe distance and speed is over 15"),
  ("both_degraded", "both sensors are degraded"), ("long_intervention", "the driver last intervened more than 15 s ago"),
  ("manual_cond", "a manual-override condition holds"),
  ("full_cond", "confidence is at least 90 and lane offset is under 25"),
  ("not_full_cond", "confidence is under 90 or lane offset is 25 or more"),
  ("lane_far", "lane offset is over 35"), ("max_angle_is", "the formula gives max angle {0}"),
  ("manual_override", "control mode is ManualOverride"), ("full_autonomous", "control mode is FullAutonomous"),
  ("assisted_driving", "control mode is AssistedDriving"), ("allow_steering", "steering is allowed"),
  ("driver_alert", "the driver is alerted"), ("confidence", "confidence level is {0}"),
  ("max_angle", "max steering angle is {0}°")]

def model : SpecModel where
  encode := encode
  rules := rules
  templates := templates
  decisions := ["manual_override", "full_autonomous", "assisted_driving", "allow_steering", "driver_alert",
                "confidence", "max_angle"]

/-! ## The same function, written directly -/

structure Out where
  mode : String
  steer : Bool
  alert : Bool
  angle : Int
  conf : Int
deriving Repr, BEq, DecidableEq

def direct (i : Input) : Out :=
  if !validState i.obstacle i.speed i.lane then
    { mode := "ManualOverride", steer := false, alert := false, angle := 0, conf := 0 }
  else
    let conf := sensorConf i.camDeg i.lidDeg
    let vis := visibilityOk i.rain i.time conf
    let close := closeObstacle i.obstacle i.speed i.rain
    let needs := needsManual i.camDeg i.lidDeg i.interv
    let mode :=
      if close || needs || !vis then "ManualOverride"
      else if conf ≥ 90 && i.lane < 25 then "FullAutonomous"
      else "AssistedDriving"
    { mode, steer := mode != "ManualOverride",
      alert := conf < 75 || (mode == "AssistedDriving" && i.lane > 35) || close,
      angle := maxSteering conf i.speed, conf }

/-! ## Theorems (for every input) -/

/-- Q2: a close obstacle (closer than the safe distance, speed over 15) always gives ManualOverride. -/
theorem close_obstacle_is_manual (i : Input)
    (h : closeObstacle i.obstacle i.speed i.rain = true) : (direct i).mode = "ManualOverride" := by
  unfold direct
  split
  · rfl
  · simp [h]

/-- ...and with steering off and the driver alerted (valid states). -/
theorem close_obstacle_no_steer_alert (i : Input)
    (h : closeObstacle i.obstacle i.speed i.rain = true) (hv : validState i.obstacle i.speed i.lane = true) :
    (direct i).steer = false ∧ (direct i).alert = true := by
  unfold direct
  simp [hv, h]

/-- Q3: clear weather, both sensors active, valid state, obstacle not close, driver intervened
within 15 s: steering is allowed, at any time of day. -/
theorem clear_active_good_allows_driving (i : Input)
    (hw : i.rain = false) (hc : i.camDeg = false) (hl : i.lidDeg = false)
    (hv : validState i.obstacle i.speed i.lane = true)
    (hn : closeObstacle i.obstacle i.speed i.rain = false)
    (hi : i.interv ≤ 15) :
    (direct i).steer = true ∧ (direct i).mode ≠ "ManualOverride" := by
  unfold direct
  rw [hw] at hn
  simp [hv, hn, hw, hc, hl, needsManual, sensorConf, visibilityOk]
  refine ⟨hi, ?_⟩
  split <;> simp

/-- In the same conditions the mode is FullAutonomous iff lane offset < 25, else Assisted. -/
theorem clear_active_good_mode (i : Input)
    (hw : i.rain = false) (hc : i.camDeg = false) (hl : i.lidDeg = false)
    (hv : validState i.obstacle i.speed i.lane = true)
    (hn : closeObstacle i.obstacle i.speed i.rain = false)
    (hi : i.interv ≤ 15) :
    (direct i).mode = if i.lane < 25 then "FullAutonomous" else "AssistedDriving" := by
  unfold direct
  rw [hw] at hn
  simp [hv, hn, hw, hc, hl, needsManual, sensorConf, visibilityOk]
  split <;> simp_all <;> omega

/-- The "clear weather" override exception never changes the result: in clear weather the time of day
is irrelevant, because night + confidence < 70 only happens with both sensors degraded, which is manual anyway. -/
theorem clear_weather_ignores_time (i : Input) (t : Int) (hw : i.rain = false) :
    direct { i with time := t } = direct i := by
  unfold direct
  simp [hw, visibilityOk, sensorConf, closeObstacle, needsManual]
  cases i.camDeg <;> cases i.lidDeg <;> simp

/-- The weaker reading, without the "good conditions", is violated (dead zone). -/
example : (direct ⟨false, false, false, 12, 50, 40, 30, 0⟩).steer = false := by decide

/-- ...and by a long gap since the driver intervened. -/
example : (direct ⟨false, false, false, 12, 60, 30, 20, 16⟩).steer = false := by decide

/-- ...and by a close obstacle. -/
example : (direct ⟨false, false, false, 12, 9, 30, 20, 0⟩).steer = false := by decide

/-- Clear + night + degraded sensors: the override exception. Camera-only degraded at night is still fine. -/
example : (direct ⟨true, false, false, 23, 60, 30, 20, 0⟩).steer = true := by decide

/-- Close obstacle is not ManualOverride when speed ≤ 15 (the obstacle test needs speed > 15). -/
example : (direct ⟨false, false, false, 12, 6, 15, 20, 0⟩).mode = "FullAutonomous" := by decide
