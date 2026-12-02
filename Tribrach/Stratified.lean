import Tribrach.Logic

/-!
# Stratified negation

`saturate` runs a program in one stage, so "unless" may only use given
predicates. This module runs a program in **strata**: rules are grouped so
that every predicate an "unless" uses is derived entirely in a lower
stratum. Each stratum starts from everything below it, so "unless" means
"nothing below derives this".

The engine stays untrusted. `Run.check` re-checks a run with the same small
checker, plus one more check per stratum: its facts are **closed** under its
rules, so the engine missed nothing. `Run.check_iff` proves that a checked
run holds exactly the facts that follow from the stratified program
(`Perfect`). That is what makes negation over derived facts sound: an
"unless" is only trusted once the stratum below it is proved complete.

`Run.why?` gives a fact's full why tree, from the given facts through every
stratum, and `Run.explain` prints it.

Diagnostics: `stratify` refuses unsafe rules (`TR0301`), cycles through
negation (`TR0303`) and repeated rule names (`TR0304`).
-/

namespace Tribrach.Logic

/-! ## Matching is complete

The closure check enumerates every way to satisfy a rule body with
`solveFacts`. These lemmas show it misses none. -/
/-- `s` binds nothing `t` doesn't, and to the same values. -/
def Sub (s t : Subst) : Prop := ∀ x v, s.lookup x = some v → t.lookup x = some v

theorem Sub.refl (s : Subst) : Sub s s := fun _ _ h => h
theorem Sub.trans {a b c : Subst} (h1 : Sub a b) (h2 : Sub b c) : Sub a c :=
  fun x v h => h2 x v (h1 x v h)

theorem lookup_cons (x v : String) (s : Subst) (y : String) :
    Subst.lookup ((x, v) :: s) y = if x = y then some v else s.lookup y := by
  unfold Subst.lookup
  by_cases h : x = y
  · simp [List.find?, h]
  · have : (x == y) = false := by simpa using h
    simp [List.find?, this, h]

/-- The value a term takes under `t`. -/
def Term.val (t : Subst) : Term → Option String
  | .const c => some c
  | .var x => t.lookup x

theorem matchTerm_complete {s t : Subst} {term : Term} {v : String}
    (hs : Sub s t) (hv : term.val t = some v) :
    ∃ s', matchTerm s term v = some s' ∧ Sub s s' ∧ Sub s' t ∧ term.val s' = some v := by
  cases term with
  | const c =>
    simp [Term.val] at hv; subst hv
    exact ⟨s, by simp [matchTerm], Sub.refl s, hs, rfl⟩
  | var x =>
    simp only [Term.val] at hv
    cases hl : s.lookup x with
    | some w =>
      have := hs x w hl
      rw [hv] at this; cases this
      exact ⟨s, by simp [matchTerm, hl], Sub.refl s, hs, by simp [Term.val, hl]⟩
    | none =>
      refine ⟨(x, v) :: s, by simp [matchTerm, hl], ?_, ?_, ?_⟩
      · intro y w hy
        rw [lookup_cons]
        by_cases h : x = y
        · subst h; rw [hl] at hy; cases hy
        · simp [h, hy]
      · intro y w hy
        rw [lookup_cons] at hy
        by_cases h : x = y
        · subst h; simp at hy; subst hy; exact hv
        · simp [h] at hy; exact hs y w hy
      · simp [Term.val, lookup_cons]


theorem Term.val_mono {a b : Subst} (h : Sub a b) {term : Term} {v : String}
    (hv : term.val a = some v) : term.val b = some v := by
  cases term with
  | const c => exact hv
  | var x => exact h x v hv

theorem mapM_val_mono {a b : Subst} (h : Sub a b) :
    ∀ {args : List Term} {vs : List String}, args.mapM (Term.val a) = some vs →
      args.mapM (Term.val b) = some vs
  | [], vs, hv => hv
  | t :: ts, vs, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hv ⊢
    cases h1 : t.val a with
    | none => simp [h1] at hv
    | some v =>
      cases h2 : ts.mapM (Term.val a) with
      | none => simp [h1, h2] at hv
      | some ws =>
        simp [h1, h2] at hv
        simp [Term.val_mono h h1, mapM_val_mono h h2, hv]

theorem matchArgs_complete : ∀ {args : List Term} {vs : List String} {s t : Subst},
    Sub s t → args.mapM (Term.val t) = some vs →
    ∃ s', matchArgs s args vs = some s' ∧ Sub s s' ∧ Sub s' t ∧ args.mapM (Term.val s') = some vs
  | [], vs, s, t, hs, hv => by
    simp at hv; subst hv; exact ⟨s, rfl, Sub.refl s, hs, rfl⟩
  | term :: ts, vs, s, t, hs, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hv
    cases h1 : term.val t with
    | none => simp [h1] at hv
    | some v =>
      cases h2 : ts.mapM (Term.val t) with
      | none => simp [h1, h2] at hv
      | some ws =>
        simp [h1, h2] at hv; subst hv
        obtain ⟨s1, hm1, hs1, h1t, hv1⟩ := matchTerm_complete hs h1
        obtain ⟨s2, hm2, hs2, h2t, hv2⟩ := matchArgs_complete h1t h2
        refine ⟨s2, ?_, Sub.trans hs1 hs2, h2t, ?_⟩
        · simp [matchArgs, hm1, hm2]
        · simp [List.mapM_cons, Term.val_mono hs2 hv1, hv2]

theorem ground_eq (s : Subst) (a : Atom) :
    ground s a = (a.args.mapM (Term.val s)).map (fun args => ({ pred := a.pred, args } : Fact)) := by
  unfold ground
  congr 2

theorem ground_mono {a b : Subst} (h : Sub a b) {x : Atom} {f : Fact}
    (hg : ground a x = some f) : ground b x = some f := by
  rw [ground_eq] at hg ⊢
  cases hm : x.args.mapM (Term.val a) with
  | none => simp [hm] at hg
  | some vs => simp [hm] at hg; simp [mapM_val_mono h hm, hg]

theorem matchAtom_complete {s t : Subst} {a : Atom} {f : Fact} (hs : Sub s t)
    (hg : ground t a = some f) :
    ∃ s', matchAtom s a f = some s' ∧ Sub s s' ∧ Sub s' t ∧ ground s' a = some f := by
  rw [ground_eq] at hg
  cases hm : a.args.mapM (Term.val t) with
  | none => simp [hm] at hg
  | some vs =>
    simp [hm] at hg; subst hg
    obtain ⟨s', h1, h2, h3, h4⟩ := matchArgs_complete hs hm
    exact ⟨s', by simp [matchAtom, h1], h2, h3, by simp [ground_eq, h4]⟩

/-- Every way to satisfy atoms from a list of facts (the checker's own
matcher, kept apart from the engine's). -/
def solveFacts (known : List Fact) : List Atom → Subst → List Subst
  | [], s => [s]
  | a :: rest, s => known.flatMap fun f =>
    match matchAtom s a f with
    | some s' => solveFacts known rest s'
    | none => []

theorem solveFacts_complete (known : List Fact) : ∀ {atoms : List Atom} {s t : Subst}
    {prem : List Fact}, Sub s t → groundAll t atoms = some prem → (∀ g ∈ prem, g ∈ known) →
    ∃ s' ∈ solveFacts known atoms s, Sub s s' ∧ Sub s' t ∧ groundAll s' atoms = some prem
  | [], s, t, prem, hs, hg, _ => by
    simp [groundAll] at hg; subst hg
    exact ⟨s, by simp [solveFacts], Sub.refl s, hs, rfl⟩
  | a :: rest, s, t, prem, hs, hg, hk => by
    simp only [groundAll] at hg
    cases h1 : ground t a with
    | none => simp [h1] at hg
    | some f =>
      cases h2 : groundAll t rest with
      | none => simp [h1, h2] at hg
      | some fs =>
        simp [h1, h2] at hg; subst hg
        obtain ⟨s1, hm, hs1, h1t, hg1⟩ := matchAtom_complete hs h1
        obtain ⟨s2, hmem, hs12, h2t, hg2⟩ :=
          solveFacts_complete known h1t h2 (fun g hg => hk g (by simp [hg]))
        refine ⟨s2, ?_, Sub.trans hs1 hs12, h2t, ?_⟩
        · simp only [solveFacts, List.mem_flatMap]
          exact ⟨f, hk f (by simp), by simp [hm, hmem]⟩
        · simp [groundAll, ground_mono hs12 hg1, hg2]


theorem mapM_val_bound {s : Subst} : ∀ {args : List Term} {vs : List String},
    args.mapM (Term.val s) = some vs → ∀ x ∈ args.flatMap Term.vars, ∃ v, s.lookup x = some v
  | [], _, _, x, hx => by simp at hx
  | t :: ts, vs, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases h1 : t.val s with
    | none => simp [h1] at h
    | some v =>
      cases h2 : ts.mapM (Term.val s) with
      | none => simp [h1, h2] at h
      | some ws =>
        simp only [List.flatMap_cons, List.mem_append] at hx
        rcases hx with hx | hx
        · cases t with
          | const c => simp [Term.vars] at hx
          | var y => simp [Term.vars] at hx; subst hx; exact ⟨v, h1⟩
        · exact mapM_val_bound h2 x hx

theorem mapM_val_of_bound {s : Subst} : ∀ {args : List Term},
    (∀ x ∈ args.flatMap Term.vars, ∃ v, s.lookup x = some v) → ∃ vs, args.mapM (Term.val s) = some vs
  | [], _ => ⟨[], rfl⟩
  | t :: ts, h => by
    obtain ⟨ws, hws⟩ := mapM_val_of_bound (args := ts) (fun x hx => h x (by simp [hx]))
    have ht : ∃ v, t.val s = some v := by
      cases t with
      | const c => exact ⟨c, rfl⟩
      | var y => exact h y (by simp [Term.vars])
    obtain ⟨v, hv⟩ := ht
    exact ⟨v :: ws, by simp [List.mapM_cons, hv, hws]⟩

theorem groundAll_bound {s : Subst} : ∀ {atoms : List Atom} {prem : List Fact},
    groundAll s atoms = some prem → ∀ b ∈ atoms, ∀ x ∈ b.args.flatMap Term.vars, ∃ v, s.lookup x = some v
  | [], _, _, b, hb => by simp at hb
  | a :: rest, prem, h, b, hb => by
    simp only [groundAll] at h
    cases h1 : ground s a with
    | none => simp [h1] at h
    | some f =>
      cases h2 : groundAll s rest with
      | none => simp [h1, h2] at h
      | some fs =>
        rcases List.mem_cons.mp hb with rfl | hb
        · rw [ground_eq] at h1
          cases hm : b.args.mapM (Term.val s) with
          | none => simp [hm] at h1
          | some vs => exact mapM_val_bound hm
        · exact groundAll_bound h2 b hb

/-- A safe rule's head and negated atoms only use variables its body binds. -/
theorem Rule.safe_vars {r : Rule} (h : r.safe = true) :
    ∀ a ∈ r.head :: r.neg, ∀ x ∈ a.args.flatMap Term.vars,
      ∃ b ∈ r.body, x ∈ b.args.flatMap Term.vars := by
  intro a ha x hx
  simp only [Rule.safe, List.all_eq_true, List.mem_flatMap, List.any_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨b, hb, hxb⟩ := h x ⟨a, ha, List.mem_flatMap.mp hx⟩
  exact ⟨b, hb, List.mem_flatMap.mpr hxb⟩

/-- Under bindings that satisfy a safe rule's body, its head and negated
atoms fill in. -/
theorem Rule.safe_ground {r : Rule} {s : Subst} {prem : List Fact} (hsafe : r.safe = true)
    (hb : groundAll s r.body = some prem) : ∀ a ∈ r.head :: r.neg, ∃ g, ground s a = some g := by
  intro a ha
  obtain ⟨vs, hvs⟩ := mapM_val_of_bound (s := s) (args := a.args) (fun x hx => by
    obtain ⟨b, hbm, hxb⟩ := Rule.safe_vars hsafe a ha x hx
    exact groundAll_bound hb b hbm x hxb)
  exact ⟨_, by rw [ground_eq, hvs]; rfl⟩


/-! ## Meaning over a lower layer -/

inductive DerivableOver (base : Fact → Prop) (rules : List Rule) : Fact → Prop
  | base {f : Fact} : base f → DerivableOver base rules f
  | byRule (r : Rule) (s : Subst) (f : Fact) (prem : List Fact) :
      r ∈ rules →
      ground s r.head = some f →
      groundAll s r.body = some prem →
      (∀ g ∈ prem, DerivableOver base rules g) →
      (∀ a ∈ r.neg, ∃ g, ground s a = some g ∧ ¬ base g) →
      DerivableOver base rules f

theorem Derivable.over {facts : List Fact} {rules : List Rule} {f : Fact}
    (h : Derivable facts rules f) : DerivableOver (· ∈ facts) rules f := by
  induction h with
  | given hf => exact .base hf
  | byRule r s f prem hr hh hb _ hn ih => exact .byRule r s f prem hr hh hb ih hn

theorem DerivableOver.congr {P Q : Fact → Prop} {rules : List Rule} (hPQ : ∀ f, P f ↔ Q f)
    {f : Fact} (h : DerivableOver P rules f) : DerivableOver Q rules f := by
  induction h with
  | base hf => exact .base ((hPQ _).mp hf)
  | byRule r s f prem hr hh hb _ hn ih =>
    exact .byRule r s f prem hr hh hb ih (fun a ha => by
      obtain ⟨g, hg, hng⟩ := hn a ha
      exact ⟨g, hg, fun hq => hng ((hPQ g).mpr hq)⟩)

/-- What a stratified program means: each stratum derives what follows from
everything below it, and its negated atoms mean "nothing below derives
this". -/
def Perfect (facts : List Fact) (strata : List (List Rule)) : Fact → Prop :=
  strata.foldl (fun P rs => DerivableOver P rs) (· ∈ facts)

/-! ## Closure: a stratum's facts are all of them -/

/-- No rule adds anything to `upper`: for every way to satisfy a rule's
body from `upper` whose negated atoms aren't in `lower`, the head is already
in `upper`. -/
def closed (lower upper : List Fact) (rules : List Rule) : Bool :=
  rules.all fun r => (solveFacts upper r.body []).all fun s =>
    !(r.neg.all (groundNot lower s)) ||
      (match ground s r.head with
       | some f => decide (f ∈ upper)
       | none => true)

theorem Sub.nil (t : Subst) : Sub [] t := fun x v h => by simp [Subst.lookup] at h

/-- A closed set that holds the lower facts holds everything that follows. -/
theorem closed_complete {lower upper : List Fact} {rules : List Rule}
    (hc : closed lower upper rules = true) (hsub : ∀ f ∈ lower, f ∈ upper)
    (hsafe : rules.all Rule.safe = true) {f : Fact}
    (h : DerivableOver (· ∈ lower) rules f) : f ∈ upper := by
  induction h with
  | base hf => exact hsub _ hf
  | byRule r s f prem hr hh hb _ hn ih =>
    have hsr : r.safe = true := List.all_eq_true.mp hsafe r hr
    obtain ⟨s', hmem, _, hs't, hb'⟩ := solveFacts_complete upper (Sub.nil s) hb ih
    have hrc := List.all_eq_true.mp (List.all_eq_true.mp hc r hr) s' hmem
    have hneg : r.neg.all (groundNot lower s') = true := by
      apply List.all_eq_true.mpr
      intro a ha
      obtain ⟨g, hg, hng⟩ := hn a ha
      obtain ⟨g', hg'⟩ := Rule.safe_ground hsr hb' a (List.mem_cons_of_mem _ ha)
      have := ground_mono hs't hg'
      rw [hg] at this; cases this
      simp [groundNot, hg', hng]
    obtain ⟨f', hf'⟩ := Rule.safe_ground hsr hb' r.head (List.mem_cons_self ..)
    have := ground_mono hs't hf'
    rw [hh] at this; cases this
    simpa [hneg, hf'] using hrc

/-! ## Checking a stratified run -/

/-- One stratum's facts, each with its why tree, checked against the facts
below it: every tree passes `Why.check`, nothing below is lost, and the
facts are closed under the stratum's rules. -/
def stageOk (lower : List Fact) (rules : List Rule) (stage : List (Fact × Why)) : Bool :=
  rules.all Rule.safe && lower.all (fun f => decide (f ∈ stage.map (·.1))) &&
    stage.all (fun p => decide (p.2.fact = p.1) && p.2.check lower rules) &&
    closed lower (stage.map (·.1)) rules

theorem stageOk_iff {lower : List Fact} {rules : List Rule} {stage : List (Fact × Why)}
    (h : stageOk lower rules stage = true) (f : Fact) :
    f ∈ stage.map (·.1) ↔ DerivableOver (· ∈ lower) rules f := by
  simp only [stageOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsafe, hsub⟩, htrees⟩, hc⟩ := h
  constructor
  · intro hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    have ht := List.all_eq_true.mp htrees p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    have := Why.check_sound lower rules p.2 ht.2
    rw [ht.1] at this
    exact this.over
  · intro hd
    exact closed_complete hc (fun g hg => by
      simpa using List.all_eq_true.mp hsub g hg) hsafe hd

/-- Check every stratum in turn, each against the facts of the one below. -/
def checkFrom : List Fact → List (List Rule) → List (List (Fact × Why)) → Bool
  | _, [], [] => true
  | lower, rs :: strata, st :: stages => stageOk lower rs st && checkFrom (st.map (·.1)) strata stages
  | _, _, _ => false

/-- The facts of the top stratum (or the given facts, with no strata). -/
def topFrom : List Fact → List (List (Fact × Why)) → List Fact
  | lower, [] => lower
  | _, st :: stages => topFrom (st.map (·.1)) stages

theorem checkFrom_iff : ∀ (strata : List (List Rule)) (stages : List (List (Fact × Why)))
    (lower : List Fact) (P : Fact → Prop), (∀ f, f ∈ lower ↔ P f) →
    checkFrom lower strata stages = true →
    ∀ f, f ∈ topFrom lower stages ↔ strata.foldl (fun P rs => DerivableOver P rs) P f
  | [], [], lower, P, hP, _, f => by simpa [topFrom] using hP f
  | [], _ :: _, _, _, _, h, _ => by simp [checkFrom] at h
  | _ :: _, [], _, _, _, h, _ => by simp [checkFrom] at h
  | rs :: strata, st :: stages, lower, P, hP, h, f => by
    simp only [checkFrom, Bool.and_eq_true] at h
    have hst : ∀ g, g ∈ st.map (·.1) ↔ DerivableOver P rs g := fun g =>
      (stageOk_iff h.1 g).trans ⟨DerivableOver.congr hP, DerivableOver.congr (fun x => (hP x).symm)⟩
    simpa [topFrom, List.foldl_cons] using checkFrom_iff strata stages _ _ hst h.2 f

/-! ## Strata from the rules

A predicate's level is at least the level of every predicate its rules use,
and more than the level of every derived predicate they negate. Given
predicates have no level: "unless" over them works in any stratum. A cycle
through negation has no levels; it is reported as `TR0303`, naming each rule
whose "unless" closes such a cycle. -/

/-- The derived predicates, in the order their first rule appears. -/
def derivedPreds (rules : List Rule) : List String :=
  (rules.map (·.head.pred)).eraseDups

/-- The derived predicates that a predicate's rules use, positively or not. -/
def usesOf (rules : List Rule) (p : String) : List String :=
  let ds := derivedPreds rules
  ((derivers rules p).flatMap (fun r => (r.body ++ r.neg).map (·.pred))).filter ds.contains

/-- Every derived predicate `p` depends on, through any number of rules. -/
def dependsOn (rules : List Rule) (p : String) : List String := Id.run do
  let mut seen : List String := []
  let mut todo := usesOf rules p
  for _ in [0:(derivedPreds rules).length + 1] do
    let fresh := todo.filter (!seen.contains ·)
    seen := seen ++ fresh.eraseDups
    todo := fresh.flatMap (usesOf rules)
  return seen

/-- Rules whose "unless" closes a cycle through negation. -/
def cycleIssues (rules : List Rule) : List Issue :=
  rules.flatMap fun r => r.neg.filterMap fun a =>
    if (derivedPreds rules).contains a.pred &&
        (a.pred == r.head.pred || (dependsOn rules a.pred).contains r.head.pred) then
      some (Issue.mk "TR0303" r.name
        s!"\"unless {a.pred}\" depends on {r.head.pred} itself, a cycle through negation with no strata; fix: derive {a.pred} without using {r.head.pred}, or drop the \"unless\"")
    else none

/-- One round of raising levels. -/
def raise (rules : List Rule) (lvl : List (String × Nat)) : List (String × Nat) :=
  let at_ (p : String) : Nat := ((lvl.find? (·.1 == p)).map (·.2)).getD 0
  let ds := derivedPreds rules
  ds.map fun p => (p, (derivers rules p).foldl (fun m r =>
    let pos := (r.body.filter (ds.contains ·.pred)).foldl (fun m a => max m (at_ a.pred)) 0
    let neg := (r.neg.filter (ds.contains ·.pred)).foldl (fun m a => max m (at_ a.pred + 1)) 0
    max m (max pos neg)) (at_ p))

/-- Split rules into strata, lowest first, keeping their order within each.
Refuses unsafe rules, repeated names and cycles through negation. -/
def stratify (rules : List Rule) : Except (List Issue) (List (List Rule)) :=
  let problems := shapeIssues rules ++ cycleIssues rules
  if !problems.isEmpty then .error problems else
    let n := (derivedPreds rules).length
    let lvl := (List.range (n + 1)).foldl (fun l _ => raise rules l)
      ((derivedPreds rules).map (·, 0))
    let levelOf (r : Rule) : Nat := ((lvl.find? (·.1 == r.head.pred)).map (·.2)).getD 0
    let top := rules.foldl (fun m r => max m (levelOf r)) 0
    .ok (((List.range (top + 1)).map fun k => rules.filter (levelOf · == k)).filter (!·.isEmpty))

/-! ## Running and checking a stratified program -/

/-- A stratified run: the strata, and for each one every fact it knows with
its why tree (lower strata's facts appear as given). -/
structure Run where
  facts : List Fact
  strata : List (List Rule)
  stages : List Db
  /-- True if every stratum reached its fixpoint before fuel ran out. -/
  complete : Bool

/-- The facts of the top stratum: everything the program derives. -/
def Run.top (r : Run) : List Fact := topFrom r.facts r.stages

/-- Run a program stratum by stratum. Each stratum starts from everything
below it, so its "unless" reads lower strata's derived facts too. -/
def run (facts : List Fact) (rules : List Rule) (fuel : Nat := 1000) : Except (List Issue) Run := do
  let strata ← stratify rules
  let mut lower := facts
  let mut stages : List Db := []
  let mut complete := true
  for rs in strata do
    let res := saturate lower rs fuel
    stages := stages ++ [res.db]
    complete := complete && res.complete
    lower := res.db.map (·.1)
  return { facts, strata, stages, complete }

/-- Re-check a run without the engine: every stratum's why trees pass
`Why.check` against the facts below it, nothing below is dropped, and each
stratum's facts are closed under its rules. -/
def Run.check (r : Run) : Bool := checkFrom r.facts r.strata r.stages

/-- **Soundness and completeness.** A run that passes `Run.check` holds
exactly the facts that follow from the stratified program: every fact it
reports follows, and nothing that follows is missing. So in a checked run
"unless p" means "p does not follow from the strata below", and a "no"
answer means "does not follow". -/
theorem Run.check_iff (r : Run) (h : r.check = true) (f : Fact) :
    f ∈ r.top ↔ Perfect r.facts r.strata f :=
  checkFrom_iff r.strata r.stages r.facts (· ∈ r.facts) (fun _ => Iff.rfl) h f

/-- Facts matching a pattern, from the top stratum, with bindings and the
stratum's why tree. -/
def Run.query (r : Run) (q : Atom) : List (Subst × Why) :=
  match r.stages.getLast? with
  | some db => db.filterMap (fun p => (matchAtom [] q p.1).map (fun s => (s, p.2)))
  | none => r.facts.filterMap (fun f => (matchAtom [] q f).map (fun s => (s, .given f)))

/-- A why tree from stratum `k` with every leaf that a lower stratum derived
replaced by that stratum's tree, so it reaches the given facts. -/
partial def Run.expand (r : Run) : Nat → Why → Why
  | k, .given f =>
    match k with
    | 0 => .given f
    | k + 1 =>
      match ((r.stages[k]?).getD []).find? (·.1 == f) with
      | some (_, w) => r.expand k w
      | none => .given f
  | k, .byRule f name s ps => .byRule f name s (ps.map (r.expand k))

/-- A fact's full why tree, from the given facts through every stratum. -/
def Run.why? (r : Run) (f : Fact) : Option Why :=
  match r.stages.getLast? with
  | some db => (db.find? (·.1 == f)).map (fun p => r.expand (r.stages.length - 1) p.2)
  | none => if r.facts.contains f then some (.given f) else none

/-- A full why tree in plain English. A negated atom over a derived
predicate reads "nothing derives …", over a given one "nothing says …". -/
partial def Run.explain (r : Run) (tpl : Templates) (indent : String := "") : Why → List String
  | .given f => [s!"{indent}- {say tpl f} (given)"]
  | .byRule f rule s ps =>
    let rules := r.strata.flatten
    let negs := match ruleNamed rules rule with
      | some ru => ru.neg.filterMap fun a => (ground s a).map fun g =>
          if (derivedPreds rules).contains a.pred then s!"nothing derives {say tpl g}"
          else s!"nothing says {say tpl g}"
      | none => []
    [s!"{indent}- {say tpl f}, by rule \"{rule}\", because:"] ++
      ps.flatMap (r.explain tpl (indent ++ "  ")) ++ negs.map (fun l => s!"{indent}  - {l}")

end Tribrach.Logic
