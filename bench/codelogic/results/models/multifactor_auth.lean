import SpecKit

/-!
# multifactor_auth: `determine_auth_result` as rules

Python model: ../model.py. Decisions are the four fields of `AuthDecision`
(`granted`, `requires_additional_factor`, `lock_account`, `step_up_auth_needed`),
plus `denied` (= not granted) so that all-false outcomes still show up in scans.
Every branch of the Python is one rule, named after its `return`.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Status | active | locked | suspended deriving Repr, DecidableEq, Inhabited
inductive Trust | unknown | registered | trusted | compromised deriving Repr, DecidableEq, Inhabited

def Status.ofString : String → Except String Status
  | "active" => .ok .active | "locked" => .ok .locked | "suspended" => .ok .suspended
  | s => .error s!"bad user_status {s}"
def Status.toString : Status → String
  | .active => "active" | .locked => "locked" | .suspended => "suspended"
def Trust.ofString : String → Except String Trust
  | "unknown" => .ok .unknown | "registered" => .ok .registered | "trusted" => .ok .trusted
  | "compromised" => .ok .compromised | s => .error s!"bad device_trust {s}"
def Trust.toString : Trust → String
  | .unknown => "unknown" | .registered => "registered" | .trusted => "trusted" | .compromised => "compromised"

structure Input where
  userStatus : Status
  deviceTrust : Trust
  passwordCorrect : Bool
  totpCorrect : Bool
  failedAttempts : Int
  maxFailedAttempts : Int
  requiresMfa : Bool
  highValue : Bool
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { userStatus := ← Status.ofString (← getStr j "user_status"),
         deviceTrust := ← Trust.ofString (← getStr j "device_trust"),
         passwordCorrect := ← getBool j "password_correct", totpCorrect := ← getBool j "totp_correct",
         failedAttempts := ← getInt j "failed_attempts", maxFailedAttempts := ← getInt j "max_failed_attempts",
         requiresMfa := ← getBool j "requires_mfa", highValue := ← getBool j "high_value_operation" }

def Input.toJson (i : Input) : Json := Json.mkObj [
  ("user_status", i.userStatus.toString), ("device_trust", i.deviceTrust.toString),
  ("password_correct", i.passwordCorrect), ("totp_correct", i.totpCorrect),
  ("failed_attempts", i.failedAttempts), ("max_failed_attempts", i.maxFailedAttempts),
  ("requires_mfa", i.requiresMfa), ("high_value_operation", i.highValue)]

def facts (i : Input) : List Fact :=
  when (i.userStatus == .locked) (fact "locked") ++
  when (i.userStatus == .suspended) (fact "suspended") ++
  when (i.userStatus == .active) (fact "active") ++
  when i.passwordCorrect (fact "pw_ok") ++
  when (!i.passwordCorrect) (fact "pw_wrong") ++
  when (i.failedAttempts + 1 ≥ i.maxFailedAttempts) (fact "lockout_reached") ++
  when i.requiresMfa (fact "mfa") ++
  when (!i.requiresMfa) (fact "no_mfa") ++
  when i.totpCorrect (fact "totp_ok") ++
  when (!i.totpCorrect) (fact "totp_wrong") ++
  when (i.deviceTrust == .trusted) (fact "trusted") ++
  when (i.deviceTrust != .trusted) (fact "untrusted") ++
  when i.highValue (fact "high_value")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  -- locked user
  { name := "line 1: locked user denied and lock", head := atom "denied", body := [atom "locked"] },
  { name := "line 1: locked user denied and lock", head := atom "lock_account", body := [atom "locked"] },
  -- suspended user
  { name := "line 2: suspended user denied", head := atom "denied", body := [atom "suspended"] },
  -- wrong password
  { name := "line 3: wrong password denied", head := atom "denied", body := [atom "active", atom "pw_wrong"] },
  { name := "line 3: wrong password reaching lockout locks", head := atom "lock_account",
    body := [atom "active", atom "pw_wrong", atom "lockout_reached"] },
  -- MFA required, TOTP wrong
  { name := "line 4: MFA required, TOTP wrong", head := atom "denied", body := [atom "active", atom "pw_ok", atom "mfa", atom "totp_wrong"] },
  { name := "line 4: MFA required, TOTP wrong", head := atom "requires_additional_factor",
    body := [atom "active", atom "pw_ok", atom "mfa", atom "totp_wrong"] },
  -- MFA passed (auth_level 2: step-up never needed)
  { name := "line 5: MFA passed grants", head := atom "granted", body := [atom "active", atom "pw_ok", atom "mfa", atom "totp_ok"] },
  -- no MFA, trusted device (auth_level 1: step-up if high value)
  { name := "line 6: trusted device, password only", head := atom "granted", body := [atom "active", atom "pw_ok", atom "no_mfa", atom "trusted"] },
  { name := "line 6: trusted device, high value needs step-up", head := atom "step_up_auth_needed",
    body := [atom "active", atom "pw_ok", atom "no_mfa", atom "trusted", atom "high_value"] },
  -- no MFA, untrusted device
  { name := "line 7: untrusted device needs extra factor", head := atom "denied", body := [atom "active", atom "pw_ok", atom "no_mfa", atom "untrusted"] },
  { name := "line 7: untrusted device needs extra factor", head := atom "requires_additional_factor",
    body := [atom "active", atom "pw_ok", atom "no_mfa", atom "untrusted"] }
]

def templates : Templates := [("locked", "the user is locked"), ("suspended", "the user is suspended"),
  ("active", "the user is active"), ("pw_ok", "the password is correct"), ("pw_wrong", "the password is wrong"),
  ("lockout_reached", "failed_attempts + 1 >= max_failed_attempts"), ("mfa", "MFA is required"),
  ("no_mfa", "MFA is not required"), ("totp_ok", "the TOTP is correct"), ("totp_wrong", "the TOTP is wrong"),
  ("trusted", "the device is trusted"), ("untrusted", "the device is not trusted"),
  ("high_value", "it is a high-value operation"),
  ("granted", "access is granted"), ("denied", "access is not granted"),
  ("requires_additional_factor", "an additional factor is required"),
  ("lock_account", "the account is locked"), ("step_up_auth_needed", "step-up authentication is needed")]

def model : SpecModel := { encode := encode, rules := rules, templates := templates, decisions := ["granted", "denied", "requires_additional_factor", "lock_account", "step_up_auth_needed"] }

/-- AuthDecision as (granted, requires_additional_factor, lock_account, step_up_auth_needed). -/
def direct (i : Input) : Bool × Bool × Bool × Bool :=
  match i.userStatus with
  | .locked => (false, false, true, false)
  | .suspended => (false, false, false, false)
  | .active =>
    if !i.passwordCorrect then (false, false, decide (i.failedAttempts + 1 ≥ i.maxFailedAttempts), false)
    else if i.requiresMfa then
      if !i.totpCorrect then (false, true, false, false)
      else (true, false, false, false)
    else if i.deviceTrust == .trusted then (true, false, false, i.highValue)
    else (false, true, false, false)

/-- Q2: a grant is never given when MFA is required and the TOTP is wrong. -/
theorem no_grant_mfa_without_totp (i : Input) :
    i.requiresMfa = true → i.totpCorrect = false → (direct i).1 = false := by
  intro h1 h2
  unfold direct
  cases hs : i.userStatus <;> simp [h1, h2]
  split <;> simp

/-- Stronger: every grant is an active user with a correct password who either passed MFA
(MFA required, TOTP correct) or needs no MFA and is on a trusted device. -/
theorem grant_cases (i : Input) : (direct i).1 = true →
    i.userStatus = .active ∧ i.passwordCorrect = true ∧
    ((i.requiresMfa = true ∧ i.totpCorrect = true) ∨ (i.requiresMfa = false ∧ i.deviceTrust = .trusted)) := by
  unfold direct
  cases hs : i.userStatus <;> simp
  cases hp : i.passwordCorrect <;> cases hm : i.requiresMfa <;> cases ht : i.totpCorrect <;> simp_all <;>
    split <;> simp_all

/-- Q3 (refutation): failed_attempts = max_failed_attempts does not always lock.
Witness: a suspended user, and also an active user with the right password. -/
theorem lock_not_always_at_max_suspended :
    ∃ i : Input, i.failedAttempts = i.maxFailedAttempts ∧ (direct i).2.2.1 = false :=
  ⟨{ userStatus := .suspended, deviceTrust := .trusted, passwordCorrect := true, totpCorrect := true,
     failedAttempts := 3, maxFailedAttempts := 3, requiresMfa := false, highValue := false }, rfl, rfl⟩

theorem lock_not_always_at_max_active :
    ∃ i : Input, i.failedAttempts = i.maxFailedAttempts ∧ i.userStatus = .active ∧ (direct i).2.2.1 = false :=
  ⟨{ userStatus := .active, deviceTrust := .trusted, passwordCorrect := true, totpCorrect := true,
     failedAttempts := 3, maxFailedAttempts := 3, requiresMfa := false, highValue := false }, rfl, rfl, rfl⟩

/-- Q3, exact condition at failed = max: lock iff locked user, or active user with a wrong password. -/
theorem lock_at_max_iff (i : Input) (h : i.failedAttempts = i.maxFailedAttempts) :
    (direct i).2.2.1 = true ↔
      (i.userStatus = .locked ∨ (i.userStatus = .active ∧ i.passwordCorrect = false)) := by
  unfold direct
  cases hs : i.userStatus <;> simp
  cases hp : i.passwordCorrect <;> simp
  · omega
  · cases hm : i.requiresMfa <;> simp
    · split <;> simp
    · cases i.totpCorrect <;> simp

/-- Step-up is only ever needed on the active, password-correct, no-MFA, trusted-device, high-value path. -/
theorem step_up_only_trusted_no_mfa (i : Input) : (direct i).2.2.2 = true →
    i.userStatus = .active ∧ i.passwordCorrect = true ∧ i.requiresMfa = false ∧ i.deviceTrust = .trusted ∧ i.highValue = true := by
  unfold direct
  cases hs : i.userStatus <;> simp
  cases hp : i.passwordCorrect <;> cases hm : i.requiresMfa <;> cases ht : i.totpCorrect <;> simp_all <;>
    split <;> simp_all
