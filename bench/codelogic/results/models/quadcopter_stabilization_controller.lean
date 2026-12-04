import SpecKit

/-!
# quadcopter_stabilization_controller: `determine_control_mode` as rules

Inputs are modelled as integers (battery %, tilt degrees, altitude m). The
Python takes floats, but every test is a strict `<` or `>` against a whole
number (15, 30, 45, 3), so a fractional value behaves like the integer
interval it falls in (e.g. 14.5 like 14, 29.9 like 29, 45.5 like 46).

Python being modelled (condensed):

    emergency = battery < 15 or (tilt > 45 and alt < 3) or imu == FAILED
    if emergency:           (approved F, force_land T, limit_tilt T, reduce_resp T)
    elif mode in (ALT_HOLD, HOVER, RETURN_HOME):
        severe = imu == FAILED or (imu == DEGRADED and gps == DEGRADED)
        if severe:          (F, F, T, T)
        elif battery < 30:  (F, F, T, F)
        else:               (T, F, F, F)
    else:                   (T, F, battery < 30 or imu == DEGRADED, gps == DEGRADED)
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Mode | manual | stabilize | altHold | hover | returnHome | emergency
deriving Repr, DecidableEq, Inhabited

inductive Health | healthy | degraded | failed
deriving Repr, DecidableEq, Inhabited

def Mode.parse : String → Except String Mode
  | "manual" => .ok .manual
  | "stabilize" => .ok .stabilize
  | "alt_hold" => .ok .altHold
  | "hover" => .ok .hover
  | "return_home" => .ok .returnHome
  | "emergency" => .ok .emergency
  | s => .error s!"unknown mode {s}"

def Mode.name : Mode → String
  | .manual => "manual" | .stabilize => "stabilize" | .altHold => "alt_hold"
  | .hover => "hover" | .returnHome => "return_home" | .emergency => "emergency"

def Health.parse : String → Except String Health
  | "healthy" => .ok .healthy
  | "degraded" => .ok .degraded
  | "failed" => .ok .failed
  | s => .error s!"unknown health {s}"

def Health.name : Health → String
  | .healthy => "healthy" | .degraded => "degraded" | .failed => "failed"

structure Input where
  mode : Mode
  battery : Int
  tilt : Int
  alt : Int
  imu : Health
  gps : Health
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { mode := ← Mode.parse (← getStr j "mode"), battery := ← getInt j "battery",
         tilt := ← getInt j "tilt", alt := ← getInt j "alt",
         imu := ← Health.parse (← getStr j "imu"), gps := ← Health.parse (← getStr j "gps") }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("mode", i.mode.name), ("battery", i.battery), ("tilt", i.tilt), ("alt", i.alt),
              ("imu", i.imu.name), ("gps", i.gps.name)]

def autonomousB (m : Mode) : Bool := m == .altHold || m == .hover || m == .returnHome
def emergencyB (i : Input) : Bool :=
  decide (i.battery < 15) || (decide (i.tilt > 45) && decide (i.alt < 3)) || i.imu == .failed
def severeB (i : Input) : Bool := i.imu == .failed || (i.imu == .degraded && i.gps == .degraded)

def facts (i : Input) : List Fact :=
  when (autonomousB i.mode) (fact "autonomous") ++
  when (i.battery < 15) (fact "battery_critical") ++
  when (i.battery < 30) (fact "battery_low") ++
  when (i.tilt > 45) (fact "tilt_dangerous") ++
  when (i.alt < 3) (fact "near_ground") ++
  when (i.imu == .failed) (fact "imu_failed") ++
  when (i.imu == .degraded) (fact "imu_degraded") ++
  when (i.gps == .degraded) (fact "gps_degraded") ++
  when (emergencyB i) (fact "emergency_needed") ++
  when (severeB i) (fact "sensors_severe")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def emerg := "emergency landing required"
def rules : List Rule := [
  -- requires_emergency_landing => (F, T, T, T)
  { name := "emergency check: force landing", head := atom "force_emergency_landing", body := [atom "emergency_needed"] },
  { name := "emergency check: limit tilt", head := atom "limit_max_tilt", body := [atom "emergency_needed"] },
  { name := "emergency check: reduce responsiveness", head := atom "reduce_responsiveness", body := [atom "emergency_needed"] },
  -- autonomous, sensors severe => (F, F, T, T)
  { name := "autonomous, sensors severe: limit tilt", head := atom "limit_max_tilt",
    body := [atom "autonomous", atom "sensors_severe"], neg := [atom "emergency_needed"] },
  { name := "autonomous, sensors severe: reduce responsiveness", head := atom "reduce_responsiveness",
    body := [atom "autonomous", atom "sensors_severe"], neg := [atom "emergency_needed"] },
  -- autonomous, sensors ok, battery low => (F, F, T, F)
  { name := "autonomous, low battery: limit tilt", head := atom "limit_max_tilt",
    body := [atom "autonomous", atom "battery_low"], neg := [atom "emergency_needed", atom "sensors_severe"] },
  -- autonomous approved => (T, F, F, F)
  { name := "autonomous approved", head := atom "approved", body := [atom "autonomous"],
    neg := [atom "emergency_needed", atom "sensors_severe", atom "battery_low"] },
  -- non-autonomous modes: always approved unless emergency
  { name := "manual/stabilize/emergency mode: approved", head := atom "approved", body := [],
    neg := [atom "emergency_needed", atom "autonomous"] },
  { name := "manual branch: low battery limits tilt", head := atom "limit_max_tilt", body := [atom "battery_low"],
    neg := [atom "emergency_needed", atom "autonomous"] },
  { name := "manual branch: degraded IMU limits tilt", head := atom "limit_max_tilt", body := [atom "imu_degraded"],
    neg := [atom "emergency_needed", atom "autonomous"] },
  { name := "manual branch: degraded GPS reduces responsiveness", head := atom "reduce_responsiveness",
    body := [atom "gps_degraded"], neg := [atom "emergency_needed", atom "autonomous"] }
]

def templates : Templates := [
  ("autonomous", "the mode is alt_hold, hover or return_home"),
  ("battery_critical", "battery is under 15%"), ("battery_low", "battery is under 30%"),
  ("tilt_dangerous", "tilt is over 45 degrees"), ("near_ground", "altitude is under 3 m"),
  ("imu_failed", "the IMU has failed"), ("imu_degraded", "the IMU is degraded"),
  ("gps_degraded", "the GPS is degraded"),
  ("emergency_needed", "an emergency landing is required (battery critical, or tilt dangerous near the ground, or IMU failed)"),
  ("sensors_severe", "sensor degradation is severe (IMU failed, or IMU and GPS both degraded)"),
  ("approved", "the mode is approved"), ("force_emergency_landing", "an emergency landing is forced"),
  ("limit_max_tilt", "max tilt is limited"), ("reduce_responsiveness", "responsiveness is reduced")]

def model : SpecModel :=
  { encode := encode, rules := rules, templates := templates,
    decisions := ["approved", "force_emergency_landing", "limit_max_tilt", "reduce_responsiveness"] }

/-- The same function, written directly: (approved, force_emergency_landing, limit_max_tilt, reduce_responsiveness). -/
def direct (i : Input) : Bool × Bool × Bool × Bool :=
  if emergencyB i then (false, true, true, true)
  else if autonomousB i.mode then
    if severeB i then (false, false, true, true)
    else if i.battery < 30 then (false, false, true, false)
    else (true, false, false, false)
  else (true, false, i.battery < 30 || i.imu == .degraded, i.gps == .degraded)

/-- Q2: autonomous modes are never approved when battery < 30. -/
theorem autonomous_never_approved_low_battery (i : Input)
    (ha : autonomousB i.mode = true) (hb : i.battery < 30) : (direct i).1 = false := by
  unfold direct
  by_cases he : emergencyB i = true
  · simp [he]
  · by_cases hs : severeB i = true <;> simp [he, ha, hs, hb]

/-- Q3: critical battery always forces an emergency landing (every mode, every sensor state). -/
theorem critical_battery_forces_landing (i : Input) (hb : i.battery < 15) :
    (direct i).2.1 = true := by
  have : emergencyB i = true := by simp [emergencyB, hb]
  simp [direct, this]

/-- Critical battery also means not approved. -/
theorem critical_battery_not_approved (i : Input) (hb : i.battery < 15) :
    (direct i).1 = false := by
  have : emergencyB i = true := by simp [emergencyB, hb]
  simp [direct, this]

/-- The forced landing is exactly the emergency condition, nothing else triggers it. -/
theorem force_landing_eq (i : Input) : (direct i).2.1 = emergencyB i := by
  unfold direct
  by_cases he : emergencyB i = true
  · simp [he]
  · have he' : emergencyB i = false := by simpa using he
    by_cases ha : autonomousB i.mode = true
    · by_cases hs : severeB i = true <;> by_cases hb : i.battery < 30 <;> simp [he', ha, hs, hb]
    · simp [he', ha]
