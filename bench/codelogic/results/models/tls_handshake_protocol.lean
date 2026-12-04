import SpecKit

/-!
# TLS 1.3 handshake outcome (`determine_handshake_outcome`) as rules

Python modelled (model.py): checks in order: replay, error_count >= 3, cipher
mismatch, group mismatch, cipher strength below policy minimum
(level>=3: 256, level 2: 192, else 128), then session resumption (valid ticket
AND resumption_policy_ok), else full handshake (cert invalid -> failure;
level>=4 without X25519 -> downgrade; else success with fs = group is X25519).
Note: `resumption_allowed_by_policy` is never called by the function; the caller
supplies `resumption_policy_ok`.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Cipher | aes256 | aes128 deriving Repr, DecidableEq, Inhabited
inductive Group | secp256r1 | x25519 deriving Repr, DecidableEq, Inhabited

def Cipher.strength : Cipher → Int
  | .aes256 => 256
  | .aes128 => 128

structure Input where
  clientCipher : Cipher
  serverCipher : Cipher
  clientGroup : Group
  serverGroup : Group
  certInvalid : Bool
  hasTicket : Bool
  ticketValid : Bool
  resumptionPolicyOk : Bool
  replay : Bool
  level : Int
  errors : Int
deriving Repr, Inhabited

def parseCipher (s : String) : Except String Cipher :=
  match s with
  | "AES_256_GCM" => pure .aes256
  | "AES_128_GCM" => pure .aes128
  | _ => throw s!"bad cipher {s}"

def parseGroup (s : String) : Except String Group :=
  match s with
  | "SECP256R1" => pure .secp256r1
  | "X25519" => pure .x25519
  | _ => throw s!"bad group {s}"

def Cipher.name : Cipher → String | .aes256 => "AES_256_GCM" | .aes128 => "AES_128_GCM"
def Group.name : Group → String | .secp256r1 => "SECP256R1" | .x25519 => "X25519"

def Input.ofJson (j : Json) : Except String Input := do
  pure {
    clientCipher := ← parseCipher (← getStr j "client_cipher")
    serverCipher := ← parseCipher (← getStr j "server_cipher")
    clientGroup := ← parseGroup (← getStr j "client_group")
    serverGroup := ← parseGroup (← getStr j "server_group")
    certInvalid := (← getStr j "cert_status") == "INVALID"
    hasTicket := ← getBool j "has_session_ticket"
    ticketValid := ← getBool j "ticket_is_valid"
    resumptionPolicyOk := ← getBool j "resumption_policy_ok"
    replay := ← getBool j "replay_detected"
    level := ← getInt j "security_policy_level"
    errors := ← getInt j "error_count" }

def Input.toJson (i : Input) : Json := Json.mkObj [
  ("client_cipher", i.clientCipher.name), ("server_cipher", i.serverCipher.name),
  ("client_group", i.clientGroup.name), ("server_group", i.serverGroup.name),
  ("cert_status", if i.certInvalid then "INVALID" else "VALID"),
  ("has_session_ticket", i.hasTicket), ("ticket_is_valid", i.ticketValid),
  ("resumption_policy_ok", i.resumptionPolicyOk), ("replay_detected", i.replay),
  ("security_policy_level", i.level), ("error_count", i.errors)]

def minStrength (level : Int) : Int :=
  if level ≥ 3 then 256 else if level ≥ 2 then 192 else 128

/-- Every condition the code tests, as a given fact. -/
def facts (i : Input) : List Fact :=
  when i.replay (fact "replay") ++
  when (i.errors ≥ 3) (fact "many_errors") ++
  when (i.clientCipher != i.serverCipher) (fact "cipher_mismatch") ++
  when (i.clientGroup != i.serverGroup) (fact "group_mismatch") ++
  when (i.clientCipher.strength < minStrength i.level) (fact "weak_cipher") ++
  when i.hasTicket (fact "ticket") ++
  when (i.ticketValid && i.resumptionPolicyOk) (fact "ticket_usable") ++
  when i.certInvalid (fact "cert_invalid") ++
  when (i.clientGroup == .x25519) (fact "fs_group") ++
  when (i.level ≥ 4) (fact "high_policy") ++
  -- all five early checks passed (the code only reaches resumption/full handshake then)
  when (!i.replay && !(i.errors ≥ 3) && i.clientCipher == i.serverCipher && i.clientGroup == i.serverGroup
        && !(i.clientCipher.strength < minStrength i.level)) (fact "passed")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

private def outcome (nm : String) (fs : Bool) (go : Bool) (rn : String) (body : List Atom) (neg : List Atom) : List Rule :=
  [{ name := rn, head := atom nm, body, neg }] ++
  (if go then [{ name := rn, head := atom "can_proceed", body, neg }] else []) ++
  (if fs then [{ name := rn, head := atom "forward_secrecy", body, neg }] else [])

def rules : List Rule :=
  outcome "REPLAY_ATTACK" false false "line 1: replay detected" [atom "replay"] [] ++
  outcome "INVALID_STATE" false false "line 2: error_count >= 3" [atom "many_errors"] [atom "replay"] ++
  outcome "COMPATIBILITY_FAILURE" false false "line 3: cipher mismatch" [atom "cipher_mismatch"] [atom "replay", atom "many_errors"] ++
  outcome "COMPATIBILITY_FAILURE" false false "line 4: group mismatch" [atom "group_mismatch"]
    [atom "replay", atom "many_errors", atom "cipher_mismatch"] ++
  outcome "SECURITY_DOWNGRADE" false false "line 5: cipher weaker than policy minimum" [atom "weak_cipher"]
    [atom "replay", atom "many_errors", atom "cipher_mismatch", atom "group_mismatch"] ++
  outcome "SESSION_RESUMPTION_SUCCESS" false true "line 6: valid ticket and resumption_policy_ok (no forward secrecy)"
    [atom "passed", atom "ticket", atom "ticket_usable"] [] ++
  -- ticket present but unusable: falls to the same checks as no ticket
  outcome "CERTIFICATE_FAILURE" false false "line 7: ticket unusable, certificate invalid"
    [atom "passed", atom "ticket", atom "cert_invalid"] [atom "ticket_usable"] ++
  outcome "SECURITY_DOWNGRADE" false false "line 8: ticket unusable, level>=4 without X25519"
    [atom "passed", atom "ticket", atom "high_policy"] [atom "ticket_usable", atom "cert_invalid", atom "fs_group"] ++
  outcome "FULL_HANDSHAKE_SUCCESS" true true "line 9: ticket unusable, full handshake, X25519 (forward secrecy)"
    [atom "passed", atom "ticket", atom "fs_group"] [atom "ticket_usable", atom "cert_invalid"] ++
  outcome "FULL_HANDSHAKE_SUCCESS" false true "line 9: ticket unusable, full handshake, SECP256R1 (no forward secrecy)"
    [atom "passed", atom "ticket"] [atom "ticket_usable", atom "cert_invalid", atom "fs_group", atom "high_policy"] ++
  outcome "CERTIFICATE_FAILURE" false false "line 10: no ticket, certificate invalid"
    [atom "passed", atom "cert_invalid"] [atom "ticket"] ++
  outcome "SECURITY_DOWNGRADE" false false "line 11: no ticket, level>=4 without X25519"
    [atom "passed", atom "high_policy"] [atom "ticket", atom "cert_invalid", atom "fs_group"] ++
  outcome "FULL_HANDSHAKE_SUCCESS" true true "line 12: no ticket, full handshake, X25519 (forward secrecy)"
    [atom "passed", atom "fs_group"] [atom "ticket", atom "cert_invalid"] ++
  outcome "FULL_HANDSHAKE_SUCCESS" false true "line 12: no ticket, full handshake, SECP256R1 (no forward secrecy)"
    [atom "passed"] [atom "ticket", atom "cert_invalid", atom "fs_group", atom "high_policy"]

def templates : Templates := [
  ("replay", "a replay was detected"), ("many_errors", "error_count is 3 or more"),
  ("cipher_mismatch", "client and server ciphers differ"), ("group_mismatch", "client and server key-exchange groups differ"),
  ("weak_cipher", "the cipher is weaker than the policy minimum (256 at level>=3, 192 at level 2, else 128)"),
  ("ticket", "a session ticket is present"), ("ticket_usable", "the ticket is valid and resumption_policy_ok is true"),
  ("cert_invalid", "the certificate is invalid"), ("fs_group", "the client group is X25519"),
  ("high_policy", "security_policy_level is 4 or more"), ("passed", "replay, error, cipher, group and strength checks all passed"),
  ("REPLAY_ATTACK", "outcome REPLAY_ATTACK"), ("INVALID_STATE", "outcome INVALID_STATE"),
  ("COMPATIBILITY_FAILURE", "outcome COMPATIBILITY_FAILURE"), ("SECURITY_DOWNGRADE", "outcome SECURITY_DOWNGRADE"),
  ("CERTIFICATE_FAILURE", "outcome CERTIFICATE_FAILURE"), ("FULL_HANDSHAKE_SUCCESS", "outcome FULL_HANDSHAKE_SUCCESS"),
  ("SESSION_RESUMPTION_SUCCESS", "outcome SESSION_RESUMPTION_SUCCESS"),
  ("can_proceed", "can_proceed is true"), ("forward_secrecy", "forward_secrecy is true")]

def model : SpecModel := { encode := encode, rules := rules, templates := templates, decisions := ["REPLAY_ATTACK", "INVALID_STATE", "COMPATIBILITY_FAILURE", "SECURITY_DOWNGRADE", "CERTIFICATE_FAILURE",
    "FULL_HANDSHAKE_SUCCESS", "SESSION_RESUMPTION_SUCCESS", "can_proceed", "forward_secrecy"] }

inductive Outcome | replay | invalidState | compat | downgrade | cert | full | resume
  deriving Repr, DecidableEq

structure Decision where
  outcome : Outcome
  fs : Bool
  strength : Int
  go : Bool
deriving Repr, DecidableEq

/-- The same function, written directly. -/
def direct (i : Input) : Decision :=
  if i.replay then ⟨.replay, false, 0, false⟩
  else if i.errors ≥ 3 then ⟨.invalidState, false, 0, false⟩
  else if i.clientCipher ≠ i.serverCipher then ⟨.compat, false, 0, false⟩
  else if i.clientGroup ≠ i.serverGroup then ⟨.compat, false, 0, false⟩
  else if i.clientCipher.strength < minStrength i.level then ⟨.downgrade, false, i.clientCipher.strength, false⟩
  else if i.hasTicket ∧ i.ticketValid ∧ i.resumptionPolicyOk then ⟨.resume, false, i.clientCipher.strength, true⟩
  else if i.certInvalid then ⟨.cert, false, 0, false⟩
  else if i.level ≥ 4 ∧ i.clientGroup ≠ .x25519 then ⟨.downgrade, false, i.clientCipher.strength, false⟩
  else ⟨.full, i.clientGroup == .x25519, i.clientCipher.strength, true⟩

/-! ## Theorems (all inputs) -/

/-- Q2: success without forward secrecy happens exactly in two situations. -/
theorem success_without_fs_iff (i : Input) :
    ((direct i).go = true ∧ (direct i).fs = false) ↔
    (¬ i.replay ∧ ¬ i.errors ≥ 3 ∧ i.clientCipher = i.serverCipher ∧ i.clientGroup = i.serverGroup ∧
     ¬ i.clientCipher.strength < minStrength i.level ∧
     ((i.hasTicket ∧ i.ticketValid ∧ i.resumptionPolicyOk) ∨
      (¬ (i.hasTicket ∧ i.ticketValid ∧ i.resumptionPolicyOk) ∧ ¬ i.certInvalid ∧ i.clientGroup ≠ .x25519 ∧ ¬ i.level ≥ 4))) := by
  unfold direct minStrength
  cases hc : i.clientCipher <;> cases hs : i.serverCipher <;> simp only [Cipher.strength] <;>
  repeat' split
  all_goals simp_all
  all_goals (try omega)
  all_goals (by_cases hx : i.serverGroup = Group.x25519 <;> by_cases ht : i.hasTicket = true <;>
    by_cases tv : i.ticketValid = true <;> simp_all <;> omega)

/-- Q3 (the property as stated): level >= 4 and a successful handshake always has forward secrecy. This is FALSE. -/
theorem high_policy_fs_fails : ∃ i : Input, i.level ≥ 4 ∧ (direct i).go = true ∧ (direct i).fs = false :=
  ⟨{ clientCipher := .aes256, serverCipher := .aes256, clientGroup := .x25519, serverGroup := .x25519,
     certInvalid := false, hasTicket := true, ticketValid := true, resumptionPolicyOk := true, replay := false,
     level := 4, errors := 0 }, by decide⟩

/-- Q3: the only way: the resumption branch. Full handshakes at level >= 4 always have forward secrecy. -/
theorem high_policy_fs_only_resumption (i : Input) (h : i.level ≥ 4) :
    (direct i).go = true → (direct i).fs = false → (direct i).outcome = .resume := by
  unfold direct
  repeat' split
  all_goals simp_all

/-- Q3 corrected: if the resumption is not usable (no ticket, invalid ticket, or resumption_policy_ok = false) then it holds. -/
theorem high_policy_fs_without_resumption (i : Input) (h : i.level ≥ 4)
    (hr : ¬ (i.hasTicket ∧ i.ticketValid ∧ i.resumptionPolicyOk)) :
    (direct i).go = true → (direct i).fs = true := by
  unfold direct
  repeat' split
  all_goals simp_all

/-- Resumption at level >= 4 needs only the caller's flag: a 256-bit cipher, same group, no errors. -/
theorem resume_at_high_policy (i : Input) (h : i.level ≥ 4) :
    (direct i).outcome = .resume ↔ (¬ i.replay ∧ ¬ i.errors ≥ 3 ∧ i.clientCipher = i.serverCipher ∧ i.clientGroup = i.serverGroup ∧
      i.clientCipher = .aes256 ∧ i.hasTicket ∧ i.ticketValid ∧ i.resumptionPolicyOk) := by
  unfold direct minStrength
  cases hc : i.clientCipher <;> cases hs : i.serverCipher <;> simp only [Cipher.strength] <;>
  repeat' split
  all_goals simp_all
  all_goals omega
