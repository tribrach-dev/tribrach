import SpecKit

/-!
# AI companion behavior system

Models `determine_companion_behavior` (model.py). Input: class, loyalty (0..6,
HOSTILE..FANATICAL), mood, trust score, needs_attention, context. Decisions:
the chosen action, `comply` (will_comply) and `risk N` (abandonment_risk_percent).
-/

open Tribrach.Logic SpecKit
open Lean (Json)

structure Input where
  cls : String
  loyalty : Int
  mood : String
  trust : Int
  needs : Bool
  context : String
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { cls := ← getStr j "class", loyalty := ← getInt j "loyalty", mood := ← getStr j "mood",
         trust := ← getInt j "trust", needs := ← getBool j "needs_attention", context := ← getStr j "context" }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("class", i.cls), ("loyalty", i.loyalty), ("mood", i.mood), ("trust", i.trust),
              ("needs_attention", i.needs), ("context", i.context)]

def moodMod (m : String) : Int :=
  if m == "happy" then 15 else if m == "content" then 5 else if m == "annoyed" then -5
  else if m == "angry" then -15 else if m == "depressed" then -10 else 0

def invalid (i : Input) : Bool :=
  (i.loyalty == 2 && 18 ≤ i.trust && i.trust ≤ 22) || i.trust < 0 || i.trust > 100

def angryOrDepressed (i : Input) : Bool := i.mood == "angry" || i.mood == "depressed"

/-- abandonment risk: 25 per true condition -/
def risk (i : Input) : Int :=
  ((if i.loyalty ≤ 1 then 1 else 0) + (if angryOrDepressed i then 1 else 0) +
   (if i.trust ≤ 20 then 1 else 0) + (if i.needs then 1 else 0)) * 25

def comply (i : Input) : Bool := i.loyalty * 15 + moodMod i.mood + i.trust / 5 ≥ 50

def combatStrong (i : Input) : Bool := i.loyalty ≥ 3 && i.trust ≥ 50
def combatRefuse (i : Input) : Bool := i.loyalty ≤ 2 && i.mood == "angry"
def socialAdvice (i : Input) : Bool := i.loyalty ≥ 4 && i.trust ≥ 60
def complainAttn (i : Input) : Bool := i.needs && i.loyalty ≤ 2

def facts (i : Input) : List Fact :=
  when (invalid i) (fact "invalid") ++
  when (risk i ≥ 75) (fact "risk_ge75") ++
  when (risk i ≥ 50) (fact "risk_ge50") ++
  [fact s!"risk_{risk i}"] ++
  when (comply i) (fact "compliant") ++
  when (i.context == "combat") (fact "combat") ++
  when (i.context == "social") (fact "social") ++
  when (i.context != "combat" && i.context != "social") (fact "no_context") ++
  when (combatStrong i) (fact "combat_strong") ++
  when (i.cls == "healer") (fact "healer") ++
  when (combatRefuse i) (fact "combat_refuse") ++
  when (socialAdvice i) (fact "social_advice") ++
  when (complainAttn i) (fact "complain_attn")

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def riskRule (n : String) : Rule :=
  { name := s!"line 4-5: reported risk {n}", head := atom "risk" [c n], body := [atom s!"risk_{n}"], neg := [atom "invalid"] }

def rules : List Rule := [
  { name := "line 2: invalid state stays silent", head := atom "stay_silent", body := [atom "invalid"] },
  { name := "line 2: invalid state reports risk 100", head := atom "risk" [c "100"], body := [atom "invalid"] },
  riskRule "0", riskRule "25", riskRule "50", riskRule "75", riskRule "100",
  { name := "line 3: risk >= 75 leaves the party", head := atom "leave_party", body := [atom "risk_ge75"], neg := [atom "invalid"] },
  { name := "line 4: compliance check", head := atom "comply", body := [atom "compliant"], neg := [atom "invalid", atom "risk_ge75"] },
  -- combat
  { name := "combat: strong healer heals", head := atom "heal_player", body := [atom "combat", atom "combat_strong", atom "healer"],
    neg := [atom "invalid", atom "risk_ge75"] },
  { name := "combat: strong non-healer attacks", head := atom "attack_enemy", body := [atom "combat", atom "combat_strong"],
    neg := [atom "invalid", atom "risk_ge75", atom "healer"] },
  { name := "combat: weak and angry refuses", head := atom "refuse_order", body := [atom "combat", atom "combat_refuse"],
    neg := [atom "invalid", atom "risk_ge75", atom "combat_strong"] },
  { name := "combat: otherwise silent (strong fails, no refusal)", head := atom "stay_silent", body := [atom "combat"],
    neg := [atom "invalid", atom "risk_ge75", atom "combat_strong", atom "combat_refuse"] },
  -- social
  { name := "social: loyal and trusting advises", head := atom "offer_advice", body := [atom "social", atom "social_advice"],
    neg := [atom "invalid", atom "risk_ge75"] },
  { name := "social: otherwise silent", head := atom "stay_silent", body := [atom "social"],
    neg := [atom "invalid", atom "risk_ge75", atom "social_advice"] },
  -- no context
  { name := "no context: needs attention and loyalty <= 2 complains", head := atom "complain", body := [atom "no_context", atom "complain_attn"],
    neg := [atom "invalid", atom "risk_ge75"] },
  { name := "no context: risk >= 50 complains", head := atom "complain", body := [atom "no_context", atom "risk_ge50"],
    neg := [atom "invalid", atom "risk_ge75", atom "complain_attn"] },
  { name := "no context: otherwise silent", head := atom "stay_silent", body := [atom "no_context"],
    neg := [atom "invalid", atom "risk_ge75", atom "complain_attn", atom "risk_ge50"] }
]

def templates : Templates := [
  ("invalid", "the state is invalid (Wary with trust 18-22, or trust outside 0-100)"),
  ("risk_ge75", "abandonment risk is 75 or more"), ("risk_ge50", "abandonment risk is 50 or more"),
  ("risk_0", "computed risk is 0"), ("risk_25", "computed risk is 25"), ("risk_50", "computed risk is 50"),
  ("risk_75", "computed risk is 75"), ("risk_100", "computed risk is 100"),
  ("compliant", "loyalty*15 + mood + trust/5 is at least 50"),
  ("combat", "context is combat"), ("social", "context is social"), ("no_context", "there is no context"),
  ("combat_strong", "loyalty >= 3 and trust >= 50"), ("healer", "the companion is a healer"),
  ("combat_refuse", "loyalty <= 2 and mood is angry"), ("social_advice", "loyalty >= 4 and trust >= 60"),
  ("complain_attn", "needs attention and loyalty <= 2"),
  ("stay_silent", "the companion stays silent"), ("leave_party", "the companion leaves the party"),
  ("heal_player", "the companion heals the player"), ("attack_enemy", "the companion attacks"),
  ("refuse_order", "the companion refuses the order"), ("offer_advice", "the companion offers advice"),
  ("complain", "the companion complains"), ("comply", "the companion will comply"),
  ("risk", "the reported abandonment risk is {0}%")]

def actions : List String := ["stay_silent", "leave_party", "heal_player", "attack_enemy", "refuse_order", "offer_advice", "complain"]

def model : SpecModel := { encode, rules, templates, decisions := actions ++ ["comply", "risk"] }

/-- The same function, written directly: (action, will_comply, reported risk). -/
def direct (i : Input) : String × Bool × Int :=
  if invalid i then ("stay_silent", false, 100)
  else if risk i ≥ 75 then ("leave_party", false, risk i)
  else
    let a :=
      if i.context == "combat" then
        (if combatStrong i then (if i.cls == "healer" then "heal_player" else "attack_enemy")
         else if combatRefuse i then "refuse_order" else "stay_silent")
      else if i.context == "social" then (if socialAdvice i then "offer_advice" else "stay_silent")
      else if complainAttn i then "complain"
      else if risk i ≥ 50 then "complain" else "stay_silent"
    (a, comply i, risk i)

/-! ## Theorems -/

/-- Safety property: in a valid state, risk >= 75 always leaves (in fact the computed risk
decides it, and the reported risk equals the computed one). -/
theorem risk75_leaves (i : Input) (hv : invalid i = false) (h : risk i ≥ 75) :
    (direct i).1 = "leave_party" ∧ (direct i).2.2 ≥ 75 := by
  unfold direct; simp [hv, h]

/-- Every output with reported risk >= 75 is either a leave, or the invalid-state stay_silent. -/
theorem reported75_leave_or_invalid (i : Input) (h : (direct i).2.2 ≥ 75) :
    (direct i).1 = "leave_party" ∨ (invalid i = true ∧ (direct i).1 = "stay_silent") := by
  by_cases hv : invalid i = true
  · simp [direct, hv]
  · by_cases hr : risk i ≥ 75
    · simp [direct, hv, hr]
    · simp only [direct, hv, hr] at h ⊢
      simp at h
      omega

/-- Leaving only happens in a valid state with computed risk >= 75. -/
theorem leave_implies_risk75 (i : Input) (h : (direct i).1 = "leave_party") :
    invalid i = false ∧ risk i ≥ 75 := by
  by_cases hv : invalid i = true
  · simp [direct, hv] at h
  · by_cases hr : risk i ≥ 75
    · exact ⟨by simpa using hv, hr⟩
    · exfalso
      simp only [direct, hv, hr] at h
      simp at h
      split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> simp_all

/-- A Devoted companion (loyalty 5) leaves exactly when: mood is angry or depressed,
trust is 0..20, and needs attention. -/
theorem devoted_leaves_iff (i : Input) (hl : i.loyalty = 5) :
    (direct i).1 = "leave_party" ↔
      (angryOrDepressed i = true ∧ 0 ≤ i.trust ∧ i.trust ≤ 20 ∧ i.needs = true) := by
  constructor
  · intro h
    obtain ⟨hv, hr⟩ := leave_implies_risk75 i h
    unfold invalid at hv
    unfold risk at hr
    simp [hl] at hv hr
    split at hr <;> split at hr <;> split at hr <;> simp_all <;> omega
  · rintro ⟨hm, h0, h20, hn⟩
    have hv : invalid i = false := by unfold invalid; simp [hl]; omega
    have hr : risk i ≥ 75 := by unfold risk; simp [hl, hm, hn]; omega
    exact (risk75_leaves i hv hr).1

/-- The invalid state can carry computed risk >= 75: Wary, angry, trust 19, needs attention
→ stays silent, reported 100. -/
theorem invalid_overrides_leave :
    direct ⟨"warrior", 2, "angry", 19, true, "combat"⟩ = ("stay_silent", false, 100) ∧
    risk ⟨"warrior", 2, "angry", 19, true, "combat"⟩ = 75 := by
  decide
