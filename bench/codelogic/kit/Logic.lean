import SpecKit

/-!
# The function as rules (replace this example with your own)

Example: a fictional greenhouse vent controller. Given the temperature (°C)
and humidity (%), it decides `open`, `half_open` or `closed`, and whether to
raise an `alert`. The Python it models:

    def vent(temp, humidity):
        if temp < -40 or temp > 80 or humidity < 0 or humidity > 100:
            return ("closed", True)          # sensor fault
        if temp >= 30:
            return ("open", temp >= 45)
        if temp >= 22 and humidity > 70:
            return ("half_open", False)
        return ("closed", False)

`encode` computes each condition the code tests as a given fact (`neg` only
sees given facts), and each `return` is a rule named after the branch, so a
why tree says which branch decided.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  temp : Int
  humidity : Int
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { temp := ← getInt j "temp", humidity := ← getInt j "humidity" }

def Input.toJson (i : Input) : Json := Json.mkObj [("temp", i.temp), ("humidity", i.humidity)]

def facts (i : Input) : List Fact :=
  when (i.temp < -40 || i.temp > 80 || i.humidity < 0 || i.humidity > 100) (fact "sensor_fault") ++
  when (i.temp ≥ 30) (fact "hot") ++
  when (i.temp ≥ 45) (fact "very_hot") ++
  when (i.temp ≥ 22) (fact "warm") ++
  when (i.humidity > 70) (fact "humid")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "line 2: sensor fault closes and alerts", head := atom "closed", body := [atom "sensor_fault"] },
  { name := "line 2: sensor fault closes and alerts", head := atom "alert", body := [atom "sensor_fault"] },
  { name := "line 4: hot opens", head := atom "open", body := [atom "hot"], neg := [atom "sensor_fault"] },
  { name := "line 4: very hot alerts", head := atom "alert", body := [atom "very_hot"], neg := [atom "sensor_fault"] },
  { name := "line 6: warm and humid half-opens", head := atom "half_open", body := [atom "warm", atom "humid"],
    neg := [atom "sensor_fault", atom "hot"] },
  { name := "line 8: otherwise closed (not warm)", head := atom "closed", body := [], neg := [atom "sensor_fault", atom "hot", atom "warm"] },
  { name := "line 8: otherwise closed (warm, not humid)", head := atom "closed", body := [atom "warm"],
    neg := [atom "sensor_fault", atom "hot", atom "humid"] }
]

def templates : Templates := [("sensor_fault", "a sensor reads out of range"), ("hot", "it is 30 °C or more"),
  ("very_hot", "it is 45 °C or more"), ("warm", "it is 22 °C or more"), ("humid", "humidity is over 70%"),
  ("open", "the vent opens"), ("half_open", "the vent half-opens"), ("closed", "the vent stays closed"),
  ("alert", "an alert is raised")]

def model : SpecModel := { encode, rules, templates, decisions := ["open", "half_open", "closed", "alert"] }

/-- The same function, written directly, to check the rules against. -/
def direct (i : Input) : String × Bool :=
  if i.temp < -40 || i.temp > 80 || i.humidity < 0 || i.humidity > 100 then ("closed", true)
  else if i.temp ≥ 30 then ("open", i.temp ≥ 45)
  else if i.temp ≥ 22 && i.humidity > 70 then ("half_open", false)
  else ("closed", false)

/-- A safety property, proved for every input: an alert never comes with a
half-open vent. `decide` can't range over all of `Int`, so prove it by cases
on the branches (`simp`/`omega`/`split`). -/
theorem no_alert_when_half_open (i : Input) : direct i = ("half_open", b) → b = false := by
  unfold direct
  split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all
