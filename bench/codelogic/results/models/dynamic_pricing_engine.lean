import SpecKit

/-!
# dynamic_pricing_engine: `determine_price` as rules

Python source: ../model.py. `determine_price` returns
`(final_price_category, margin_enforced, price_valid)`.

`facts` computes every condition the code tests (invalid stacking, out of
stock, the first matching branch of `_combine_discounts`, the VIP quorum, the
cost flag) as given facts, and `rules` derive the decisions from them, one rule
per branch, named after the Python function and branch.
-/

open Tribrach.Logic SpecKit
open Lean (Json)

inductive Tier | bronze | silver | gold | platinum
deriving DecidableEq, Repr, Inhabited

inductive Stock | outOfStock | criticalLow | low | normal | high
deriving DecidableEq, Repr, Inhabited

inductive Disc | none | small | medium | large | veryLarge
deriving DecidableEq, Repr, Inhabited

inductive Cat | zeroPrice | belowCost | atMinMargin | profitable
deriving DecidableEq, Repr, Inhabited

def Tier.parse : String → Except String Tier
  | "Bronze" => .ok .bronze | "Silver" => .ok .silver | "Gold" => .ok .gold
  | "Platinum" => .ok .platinum | s => .error s!"bad tier {s}"
def Tier.name : Tier → String
  | .bronze => "Bronze" | .silver => "Silver" | .gold => "Gold" | .platinum => "Platinum"

def Stock.parse : String → Except String Stock
  | "OutOfStock" => .ok .outOfStock | "CriticalLow" => .ok .criticalLow | "Low" => .ok .low
  | "Normal" => .ok .normal | "High" => .ok .high | s => .error s!"bad inventory {s}"
def Stock.name : Stock → String
  | .outOfStock => "OutOfStock" | .criticalLow => "CriticalLow" | .low => "Low"
  | .normal => "Normal" | .high => "High"

def Disc.parse : String → Except String Disc
  | "NoDiscount" => .ok .none | "Small" => .ok .small | "Medium" => .ok .medium
  | "Large" => .ok .large | "VeryLarge" => .ok .veryLarge | s => .error s!"bad discount {s}"
def Disc.name : Disc → String
  | .none => "NoDiscount" | .small => "Small" | .medium => "Medium"
  | .large => "Large" | .veryLarge => "VeryLarge"

def Cat.name : Cat → String
  | .zeroPrice => "ZeroPrice" | .belowCost => "BelowCost"
  | .atMinMargin => "AtMinMargin" | .profitable => "ProfitablePrice"

structure Input where
  stock : Stock
  tier : Tier
  coupon : Disc
  flash : Disc
  loyalty : Bool
  orders : Bool
  cost : Bool
deriving Repr, Inhabited

def Input.ofJson (j : Json) : Except String Input := do
  pure { stock := ← Stock.parse (← getStr j "inventory"), tier := ← Tier.parse (← getStr j "tier"),
         coupon := ← Disc.parse (← getStr j "coupon_disc"), flash := ← Disc.parse (← getStr j "flash_disc"),
         loyalty := ← getBool j "loyalty_high", orders := ← getBool j "orders_high",
         cost := ← getBool j "cost_high" }

def Input.toJson (i : Input) : Json :=
  Json.mkObj [("inventory", i.stock.name), ("tier", i.tier.name), ("coupon_disc", i.coupon.name),
    ("flash_disc", i.flash.name), ("loyalty_high", i.loyalty), ("orders_high", i.orders), ("cost_high", i.cost)]

/-! ## The Python helpers, directly -/

def tierDisc : Tier → Disc
  | .bronze => .none | .silver => .small | .gold => .medium | .platinum => .large

def invalidStack (c f : Disc) : Bool :=
  (c == .medium && f == .veryLarge) || (c == .large && f == .large)

def vipOf (t : Tier) (l o : Bool) : Bool :=
  ((t == .platinum).toNat + l.toNat + o.toNat) ≥ 2

/-- `_combine_discounts` before the VIP boost: which branch (1..8) matched, and its level. -/
def base (t : Tier) (c f : Disc) : Nat × Disc :=
  let td := tierDisc t
  if td == .none && c == .none && f == .none then (1, .none)
  else if td == .small && c == .none && f == .none then (2, .small)
  else if td == .medium && c == .small && f == .none then (3, .medium)
  else if td == .large && c == .medium && f == .small then (4, .veryLarge)
  else if f == .veryLarge then (5, .veryLarge)
  else if c == .large then (6, .veryLarge)
  else if c == .medium && f == .medium then (7, .large)
  else (8, .medium)

def boost : Disc → Disc
  | .none => .small | .small => .medium | .medium => .large | .large => .veryLarge | .veryLarge => .veryLarge

def totalDisc (t : Tier) (c f : Disc) (vip : Bool) : Disc :=
  let b := (base t c f).2
  if vip && f != .veryLarge then boost b else b

def marginEnforced (cost : Bool) (total : Disc) : Bool :=
  if total == .veryLarge then cost else if total == .large then cost else false

def categorize (enforced cost : Bool) (inv : Stock) : Cat :=
  if inv == .outOfStock then .zeroPrice
  else if enforced && cost then .atMinMargin
  else if enforced then .belowCost
  else .profitable

/-- `determine_price`, written directly: (category, margin_enforced, price_valid). -/
def direct (i : Input) : Cat × Bool × Bool :=
  if invalidStack i.coupon i.flash then (.zeroPrice, false, false)
  else if i.stock == .outOfStock then (.zeroPrice, false, false)
  else
    let vip := vipOf i.tier i.loyalty i.orders
    let total := totalDisc i.tier i.coupon i.flash vip
    let me := marginEnforced i.cost total
    (categorize me i.cost i.stock, me, true)

/-! ## Facts and rules -/

def facts (i : Input) : List Fact :=
  let vip := vipOf i.tier i.loyalty i.orders
  let inv := invalidStack i.coupon i.flash
  let oos := i.stock == .outOfStock
  when inv (fact "invalid_stack") ++
  when oos (fact "out_of_stock") ++
  when (!inv && !oos) (fact "valid") ++
  when (i.tier == .platinum) (fact "platinum") ++
  when i.loyalty (fact "loyalty_high") ++
  when i.orders (fact "orders_high") ++
  when vip (fact "vip") ++
  when (i.flash == .veryLarge) (fact "flash_very_large") ++
  when i.cost (fact "cost_high") ++
  [fact s!"base_branch_{(base i.tier i.coupon i.flash).1}"]

def encode (j : Json) : Except String (List Fact) := do pure (facts (← Input.ofJson j))

def rules : List Rule := [
  { name := "determine_price: invalid stacking (Medium coupon + VeryLarge flash, or Large + Large) -> ZeroPrice, invalid",
    head := atom "category" [c "ZeroPrice"], body := [atom "invalid_stack"] },
  { name := "determine_price: out of stock -> ZeroPrice, invalid",
    head := atom "category" [c "ZeroPrice"], body := [atom "out_of_stock"], neg := [atom "invalid_stack"] },
  { name := "determine_price: stacking ok and in stock -> price valid",
    head := atom "price_valid", body := [atom "valid"] },
  -- _combine_discounts: first matching branch
  { name := "_combine_discounts branch 1: tier None, coupon None, flash None -> None",
    head := atom "base_none", body := [atom "base_branch_1"] },
  { name := "_combine_discounts branch 2: tier Small only -> Small",
    head := atom "base_small", body := [atom "base_branch_2"] },
  { name := "_combine_discounts branch 3: tier Medium, coupon Small, no flash -> Medium",
    head := atom "base_medium", body := [atom "base_branch_3"] },
  { name := "_combine_discounts branch 4: tier Large, coupon Medium, flash Small -> VeryLarge",
    head := atom "base_very_large", body := [atom "base_branch_4"] },
  { name := "_combine_discounts branch 5: flash VeryLarge -> VeryLarge",
    head := atom "base_very_large", body := [atom "base_branch_5"] },
  { name := "_combine_discounts branch 6: coupon Large -> VeryLarge",
    head := atom "base_very_large", body := [atom "base_branch_6"] },
  { name := "_combine_discounts branch 7: coupon Medium and flash Medium -> Large",
    head := atom "base_large", body := [atom "base_branch_7"] },
  { name := "_combine_discounts branch 8: default aggregation -> Medium",
    head := atom "base_medium", body := [atom "base_branch_8"] },
  -- VIP boost (applies when VIP and flash is not VeryLarge)
  { name := "VIP boost: base VeryLarge stays VeryLarge",
    head := atom "total_very_large", body := [atom "base_very_large"] },
  { name := "VIP boost: base Large + VIP (flash not VeryLarge) -> VeryLarge",
    head := atom "total_very_large", body := [atom "base_large", atom "vip"], neg := [atom "flash_very_large"] },
  { name := "no VIP boost: base Large stays Large",
    head := atom "total_large", body := [atom "base_large"], neg := [atom "vip"] },
  { name := "VIP boost: base Medium + VIP (flash not VeryLarge) -> Large",
    head := atom "total_large", body := [atom "base_medium", atom "vip"], neg := [atom "flash_very_large"] },
  { name := "no VIP boost: base Medium stays Medium (below Large)",
    head := atom "total_below_large", body := [atom "base_medium"], neg := [atom "vip"] },
  { name := "VIP boost: base Small -> Medium or less (below Large)",
    head := atom "total_below_large", body := [atom "base_small"] },
  { name := "VIP boost: base None -> Small or less (below Large)",
    head := atom "total_below_large", body := [atom "base_none"] },
  -- _check_margin_enforcement
  { name := "_check_margin_enforcement: total VeryLarge and cost high -> enforce",
    head := atom "margin_enforced", body := [atom "valid", atom "total_very_large", atom "cost_high"] },
  { name := "_check_margin_enforcement: total Large and cost high -> enforce",
    head := atom "margin_enforced", body := [atom "valid", atom "total_large", atom "cost_high"] },
  -- _categorize_price
  { name := "_categorize_price: enforced and cost high -> AtMinMargin",
    head := atom "category" [c "AtMinMargin"], body := [atom "margin_enforced", atom "cost_high"] },
  { name := "_categorize_price: enforced and cost not high -> BelowCost",
    head := atom "category" [c "BelowCost"], body := [atom "margin_enforced"], neg := [atom "cost_high"] },
  { name := "_categorize_price: not enforced (cost not high) -> ProfitablePrice",
    head := atom "category" [c "ProfitablePrice"], body := [atom "valid"], neg := [atom "cost_high"] },
  { name := "_categorize_price: not enforced (total below Large) -> ProfitablePrice",
    head := atom "category" [c "ProfitablePrice"], body := [atom "valid", atom "cost_high", atom "total_below_large"] }
]

def templates : Templates := [
  ("invalid_stack", "the coupon/flash pair is a dead zone"), ("out_of_stock", "the item is out of stock"),
  ("valid", "stacking is valid and the item is in stock"), ("platinum", "the tier is Platinum"),
  ("loyalty_high", "loyalty is high"), ("orders_high", "orders are high"),
  ("vip", "VIP quorum holds (at least 2 of Platinum, loyalty high, orders high)"),
  ("flash_very_large", "the flash discount is VeryLarge"), ("cost_high", "cost is high"),
  ("base_branch_1", "combine branch 1 matched"), ("base_branch_2", "combine branch 2 matched"),
  ("base_branch_3", "combine branch 3 matched"), ("base_branch_4", "combine branch 4 matched"),
  ("base_branch_5", "combine branch 5 matched"), ("base_branch_6", "combine branch 6 matched"),
  ("base_branch_7", "combine branch 7 matched"), ("base_branch_8", "combine branch 8 matched"),
  ("base_none", "the base total discount is NoDiscount"), ("base_small", "the base total discount is Small"),
  ("base_medium", "the base total discount is Medium"), ("base_large", "the base total discount is Large"),
  ("base_very_large", "the base total discount is VeryLarge"),
  ("total_very_large", "the total discount is VeryLarge"), ("total_large", "the total discount is Large"),
  ("total_below_large", "the total discount is below Large"),
  ("margin_enforced", "minimum margin is enforced"), ("price_valid", "the price is valid"),
  ("category", "the final price category is $1")]

def model : SpecModel := { encode, rules, templates, decisions := ["category", "margin_enforced", "price_valid"] }

/-! ## Theorems, for every input (all 4000 combinations of the finite inputs) -/

/-- Platinum + loyalty or orders high is VIP (quorum). -/
theorem platinum_vip_quorum (t : Tier) (l o : Bool) (h : t = .platinum) (hl : (l || o) = true) :
    vipOf t l o = true := by
  subst h; cases l <;> cases o <;> simp_all [vipOf]

/-- The safety property at the level the code checks it: a valid price whose *total* discount
is VeryLarge on a high-cost product always enforces the margin. -/
theorem very_large_total_enforces (i : Input)
    (hv : invalidStack i.coupon i.flash = false) (hs : (i.stock == .outOfStock) = false)
    (ht : totalDisc i.tier i.coupon i.flash (vipOf i.tier i.loyalty i.orders) = .veryLarge)
    (hc : i.cost = true) : (direct i).2.1 = true ∧ (direct i).1 = .atMinMargin := by
  obtain ⟨inv, t, c, f, l, o, cost⟩ := i
  simp only at *
  subst hc
  simp [direct, hv, hs, ht, marginEnforced, categorize]

/-- Same, stated for the *flash* input. It is violated; the exact condition is the next theorem. -/
theorem flash_very_large_not_always_enforced :
    ∃ i : Input, i.flash = .veryLarge ∧ i.cost = true ∧ (direct i).2.1 = false := by
  exact ⟨⟨.normal, .bronze, .medium, .veryLarge, false, false, true⟩, rfl, rfl, by decide⟩

/-- Exactly when a VeryLarge flash discount on a high-cost product fails to enforce the margin:
out of stock, or a Medium coupon (dead zone). -/
theorem flash_very_large_enforces_iff (i : Input) (hf : i.flash = .veryLarge) (hc : i.cost = true) :
    (direct i).2.1 = true ↔ (i.stock ≠ .outOfStock ∧ i.coupon ≠ .medium) := by
  obtain ⟨inv, t, c, f, l, o, cost⟩ := i
  simp only at *
  subst hf hc
  cases inv <;> cases t <;> cases c <;> cases l <;> cases o <;> decide

/-- A VeryLarge *coupon* does not by itself enforce: it is not in the combine branches. -/
theorem coupon_very_large_not_always_enforced :
    ∃ i : Input, i.coupon = .veryLarge ∧ i.cost = true ∧ i.stock ≠ .outOfStock ∧ (direct i).2.1 = false := by
  exact ⟨⟨.normal, .bronze, .veryLarge, .none, false, false, true⟩, rfl, rfl, by decide, by decide⟩

/-- Platinum + VIP + high cost enforces the margin whenever the price is valid. -/
theorem platinum_vip_enforces (i : Input) (ht : i.tier = .platinum) (hv : (i.loyalty || i.orders) = true)
    (hc : i.cost = true) (hs : invalidStack i.coupon i.flash = false)
    (ho : (i.stock == .outOfStock) = false) : (direct i).2.1 = true := by
  obtain ⟨inv, t, c, f, l, o, cost⟩ := i
  simp only at *
  subst ht hc
  cases inv <;> cases c <;> cases f <;> cases l <;> cases o <;> simp_all [direct, vipOf, totalDisc, base, tierDisc, boost, marginEnforced, invalidStack]

/-- Platinum + VIP never enforces the margin when cost is not high, or the price is invalid. -/
theorem platinum_vip_enforces_only_if (i : Input) (ht : i.tier = .platinum) (hv : (i.loyalty || i.orders) = true)
    (h : (direct i).2.1 = true) :
    i.cost = true ∧ i.stock ≠ .outOfStock ∧ invalidStack i.coupon i.flash = false := by
  obtain ⟨inv, t, c, f, l, o, cost⟩ := i
  simp only at *
  subst ht
  cases inv <;> cases c <;> cases f <;> cases l <;> cases o <;> cases cost <;> simp_all [direct, vipOf, totalDisc, base, tierDisc, boost, marginEnforced, invalidStack]

/-- `BelowCost` is unreachable. -/
theorem below_cost_unreachable (i : Input) : (direct i).1 ≠ .belowCost := by
  obtain ⟨inv, t, c, f, l, o, cost⟩ := i
  cases inv <;> cases t <;> cases c <;> cases f <;> cases l <;> cases o <;> cases cost <;> decide
