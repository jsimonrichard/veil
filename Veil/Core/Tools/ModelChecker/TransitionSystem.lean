module

public import Veil.Core.Tools.ModelChecker.ExecutionOutcome

@[expose] public section

namespace Veil

structure TransitionSystem (ρ : Type) (σ : Type) (l : outParam Type) where

/-- A relational transition system is parametrised by:
  - `ρ` - the type of the background theory (immutable state) it operates in
  - `σ` - the type of the state it operates on
  - `l` - the type of the transition labels (including the names of the
  transitions and the parameters they take)
  - `assumptions` - the set of acceptable background theories
  - `init` - the set of initial states, indexed by background theory they
  operate in
  - `tr` - the transition relation

A relational transition system might or might be executable, depending on
whether `assumptions`, `init`, and `tr` are decidable.
-/
@[grind]
structure RelationalTransitionSystem (ρ : Type) (σ : Type) (l : outParam Type) extends TransitionSystem ρ σ l where
  /-- The set of acceptable background theories -/
  assumptions : ρ → Prop
  /-- The set of initial states, indexed by background theory -/
  init : ρ → σ → Prop
  /-- The transition relation -/
  tr : ρ → σ → l → σ → Prop

attribute [grind] RelationalTransitionSystem.assumptions RelationalTransitionSystem.init RelationalTransitionSystem.tr

structure LawfulRelationalTransitionSystem (ρ : Type) (σ : Type) (l : outParam Type) extends RelationalTransitionSystem ρ σ l where
  /-- The initial states satisfy the assumptions -/
  initSatisfiesAssumptions : ∀ (th : ρ) (s : σ), init th s → assumptions th

namespace RelationalTransitionSystem

/-- A version of the transition relation that "hides" which particular
transition was taken. -/
@[grind]
def next (sys : RelationalTransitionSystem ρ σ l) (th : ρ) (s s' : σ) : Prop :=
  ∃ label, sys.tr th s label s'

/-- Reachability relation, indexed by background theory -/
@[grind cases, grind intro]
inductive reachable (sys : RelationalTransitionSystem ρ σ l) (th : ρ) : σ → Prop where
  | init : ∀ (s : σ), sys.assumptions th → sys.init th s → sys.reachable th s
  | step : ∀ (s s' : σ), sys.reachable th s → sys.next th s s' → sys.reachable th s'

/-- A state predicate holds in every reachable state of the concrete system. -/
def isInvariant (sys : RelationalTransitionSystem ρ σ l) (inv : ρ → σ → Prop) : Prop :=
  ∀ th s, sys.reachable th s → inv th s

/-- Assumptions hold in all reachable states. -/
@[grind .]
theorem reachable_assumptions (sys : RelationalTransitionSystem ρ σ l) (th : ρ) (s : σ) (h : reachable sys th s) : sys.assumptions th := by
  induction h with
  | init s has hinit => assumption
  | step s s' h2 hn ih => assumption

/-- Reachability is preserved under inclusion of transition systems. -/
@[grind .]
theorem reachable_inclusion (sys : RelationalTransitionSystem ρ σ l) (sys' : RelationalTransitionSystem ρ σ l)
  (hass_implies : ∀ (r : ρ), sys.assumptions r → sys'.assumptions r)
  (hinit_implies : ∀ (r : ρ) (st : σ), sys.init r st → sys'.init r st)
  (hnext_implies : ∀ (r : ρ) (st st' : σ), sys.next r st st' → sys'.next r st st') :
  ∀ (r : ρ) (st : σ), sys.reachable r st → sys'.reachable r st := by
  intro r st h
  induction h with
  | init s has hinit => apply reachable.init _ (hass_implies r has) (hinit_implies r s hinit)
  | step s s' h2 hn ih => apply reachable.step ; apply ih ; apply hnext_implies ; assumption


/-- Reachability in exactly `n` steps, indexed by background theory. -/
inductive reachableIn (sys : RelationalTransitionSystem ρ σ l) (th : ρ) : Nat → σ → Prop where
  | init : ∀ (s : σ), sys.assumptions th → sys.init th s → sys.reachableIn th 0 s
  | step : ∀ (n : Nat) (s s' : σ), sys.reachableIn th n s → sys.next th s s' → sys.reachableIn th (n + 1) s'

theorem reachableIn_zero_iff (sys : RelationalTransitionSystem ρ σ l) (th : ρ) (s : σ) :
    sys.reachableIn th 0 s ↔ sys.assumptions th ∧ sys.init th s := by
  constructor
  · intro h; cases h with
    | init _ has hinit => exact ⟨has, hinit⟩
  · intro ⟨has, hinit⟩; exact .init s has hinit

/-- The unrolling lemma: a run of `n + 1` steps is a run of `n` steps and one more step. -/
theorem reachableIn_succ_iff (sys : RelationalTransitionSystem ρ σ l) (th : ρ) (n : Nat) (s' : σ) :
    sys.reachableIn th (n + 1) s' ↔ ∃ s, sys.reachableIn th n s ∧ sys.next th s s' := by
  constructor
  · intro h; cases h with
    | step _ s _ hs hn => exact ⟨s, hs, hn⟩
  · intro ⟨s, hs, hn⟩; exact .step n s s' hs hn

theorem reachableIn_reachable (sys : RelationalTransitionSystem ρ σ l) (th : ρ) (n : Nat) (s : σ)
    (h : sys.reachableIn th n s) : sys.reachable th s := by
  induction h with
  | init s has hinit => exact .init s has hinit
  | step _ s s' _ hn ih => exact .step s s' ih hn

theorem reachable_iff_exists_reachableIn (sys : RelationalTransitionSystem ρ σ l) (th : ρ) (s : σ) :
    sys.reachable th s ↔ ∃ n, sys.reachableIn th n s := by
  constructor
  · intro h
    induction h with
    | init s has hinit => exact ⟨0, .init s has hinit⟩
    | step s s' _ hn ih =>
      let ⟨n, hs⟩ := ih
      exact ⟨n + 1, .step n s s' hs hn⟩
  · intro ⟨n, h⟩; exact sys.reachableIn_reachable th n s h

/-- A path of exactly `n` steps from `s` to `s'`, indexed by background theory. Unlike
`reachableIn`, it starts anywhere, not in an initial state. -/
inductive stepsIn (sys : RelationalTransitionSystem ρ σ l) (th : ρ) : σ → Nat → σ → Prop where
  | refl : ∀ (s : σ), sys.stepsIn th s 0 s
  | step : ∀ (n : Nat) (s s' s'' : σ), sys.next th s s' → sys.stepsIn th s' n s'' →
      sys.stepsIn th s (n + 1) s''

theorem stepsIn_zero_iff (sys : RelationalTransitionSystem ρ σ l) (th : ρ) (s s' : σ) :
    sys.stepsIn th s 0 s' ↔ s' = s := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; exact .refl _

/-- A path of `n + 1` steps is a step and a path of `n` steps. -/
theorem stepsIn_succ_iff (sys : RelationalTransitionSystem ρ σ l) (th : ρ) (n : Nat) (s s'' : σ) :
    sys.stepsIn th s (n + 1) s'' ↔ ∃ s', sys.next th s s' ∧ sys.stepsIn th s' n s'' := by
  constructor
  · intro h; cases h with
    | step _ _ s' _ hn hs => exact ⟨s', hn, hs⟩
  · intro ⟨s', hn, hs⟩; exact .step n s s' s'' hn hs

/-- A path of `n` steps followed by one more step is a path of `n + 1` steps. -/
theorem stepsIn_snoc (sys : RelationalTransitionSystem ρ σ l) (th : ρ) {n : Nat} {s s' s'' : σ}
    (h : sys.stepsIn th s n s') (hn : sys.next th s' s'') : sys.stepsIn th s (n + 1) s'' := by
  induction h with
  | refl s => exact .step 0 s s'' s'' hn (.refl s'')
  | step n s s₁ _ hn₁ _ ih => exact .step (n + 1) s s₁ s'' hn₁ (ih hn)

/-- A state is reachable in `n` steps exactly when a path of `n` steps leads to it from an initial
state. -/
theorem reachableIn_iff_stepsIn (sys : RelationalTransitionSystem ρ σ l) (th : ρ) (n : Nat) (s : σ) :
    sys.reachableIn th n s ↔ ∃ s₀, sys.assumptions th ∧ sys.init th s₀ ∧ sys.stepsIn th s₀ n s := by
  constructor
  · intro h
    induction h with
    | init s has hinit => exact ⟨s, has, hinit, .refl s⟩
    | step n s s' _ hn ih =>
      obtain ⟨s₀, has, hinit, hs⟩ := ih
      exact ⟨s₀, has, hinit, sys.stepsIn_snoc th hs hn⟩
  · intro ⟨s₀, has, hinit, hs⟩
    suffices ∀ k s₁, sys.reachableIn th k s₁ → ∀ {m s}, sys.stepsIn th s₁ m s →
        sys.reachableIn th (k + m) s by simpa using this 0 s₀ (.init s₀ has hinit) hs
    intro k s₁ hr m s hs
    induction hs generalizing k with
    | refl => exact hr
    | step m s₁ s₂ _ hn _ ih =>
      have := ih (k + 1) (.step k s₁ s₂ hr hn)
      rwa [Nat.add_assoc, Nat.add_comm 1 m] at this

/-- The padding lemma: a path of `n` steps from `s` to `s'`, as the states `f 0 … f n` it visits,
followed by stutters that stay in `s'`. -/
theorem stepsIn_padded (sys : RelationalTransitionSystem ρ σ l) (th : ρ) {n : Nat} {s s' : σ}
    (h : sys.stepsIn th s n s') :
    ∃ f : Nat → σ, f 0 = s ∧ (∀ i < n, sys.next th (f i) (f (i + 1))) ∧ ∀ m, n ≤ m → f m = s' := by
  induction h with
  | refl s => exact ⟨fun _ => s, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | step n s s₁ s₂ hn _ ih =>
    obtain ⟨f, hf0, hsteps, hend⟩ := ih
    refine ⟨fun i => if i = 0 then s else f (i - 1), rfl, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simpa [hf0] using hn
      | succ i => simpa using hsteps i (by omega)
    · intro m hm
      have : m ≠ 0 := by omega
      simp only [this, ite_false]
      exact hend (m - 1) (by omega)

/-! ### Lock-step simulation

Two theories of one system, related by `R` on states: each step under `th₁` from a state related to
`s₂` is matched by a step under `th₂` from `s₂` that keeps the states related. Then every path of
`n` steps under `th₁` is matched by one of `n` steps under `th₂`. This is the step of a proof that a
property of the number of steps (such as the time until an event) is the same for both theories. -/

/-- A path of `n` steps under `th₁` from a state related to `s₂` is matched by a path of `n` steps
under `th₂` from `s₂`, ending in related states. -/
theorem stepsIn_simulate (sys : RelationalTransitionSystem ρ σ l) {th₁ th₂ : ρ} (R : σ → σ → Prop)
    (hstep : ∀ s₁ s₂ s₁', R s₁ s₂ → sys.next th₁ s₁ s₁' → ∃ s₂', sys.next th₂ s₂ s₂' ∧ R s₁' s₂')
    {n : Nat} {s₁ s₁' : σ} (h : sys.stepsIn th₁ s₁ n s₁') :
    ∀ {s₂}, R s₁ s₂ → ∃ s₂', sys.stepsIn th₂ s₂ n s₂' ∧ R s₁' s₂' := by
  induction h with
  | refl s => exact fun hR => ⟨_, .refl _, hR⟩
  | step n s s' s'' hn _ ih =>
    intro s₂ hR
    obtain ⟨t', ht', hR'⟩ := hstep s s₂ s' hR hn
    obtain ⟨t'', ht'', hR''⟩ := ih hR'
    exact ⟨t'', .step n s₂ t' t'' ht' ht'', hR''⟩

/-- A state reachable in `n` steps under `th₁` is related to one reachable in `n` steps under `th₂`,
when every initial state of `th₁` is related to one of `th₂` and the steps are simulated. -/
theorem reachableIn_simulate (sys : RelationalTransitionSystem ρ σ l) {th₁ th₂ : ρ}
    (R : σ → σ → Prop)
    (hinit : ∀ s₁, sys.assumptions th₁ → sys.init th₁ s₁ →
      sys.assumptions th₂ ∧ ∃ s₂, sys.init th₂ s₂ ∧ R s₁ s₂)
    (hstep : ∀ s₁ s₂ s₁', R s₁ s₂ → sys.next th₁ s₁ s₁' → ∃ s₂', sys.next th₂ s₂ s₂' ∧ R s₁' s₂')
    {n : Nat} {s₁ : σ} (h : sys.reachableIn th₁ n s₁) :
    ∃ s₂, sys.reachableIn th₂ n s₂ ∧ R s₁ s₂ := by
  obtain ⟨s₀, has, hinit₀, hs⟩ := (sys.reachableIn_iff_stepsIn th₁ n s₁).1 h
  obtain ⟨has₂, t₀, ht₀, hR₀⟩ := hinit s₀ has hinit₀
  obtain ⟨t, ht, hR⟩ := sys.stepsIn_simulate R hstep hs hR₀
  exact ⟨t, (sys.reachableIn_iff_stepsIn th₂ n t).2 ⟨t₀, has₂, ht₀, ht⟩, hR⟩

/-! ### Simulation through a product

A product system `prod` runs two copies of `sys`, seen through the projections `π₁` and `π₂`. When
the product can follow every step of the first copy (`hfollow`) and each product step is a step of
the second copy (`hsound`), the reachable states of the product relate the two theories step for
step. Both hypotheses may use the reachability of the product state, so an invariant of the product
can discharge them. -/

/-- A state reachable in `n` steps under `th₁` is the first projection of a reachable product state
whose second projection is reachable in `n` steps under `th₂`. -/
theorem reachableIn_simulate_product (sys : RelationalTransitionSystem ρ σ l)
    (prod : RelationalTransitionSystem ρP σP lP) (thP : ρP) {th₁ th₂ : ρ} (π₁ π₂ : σP → σ)
    (hinit₁ : ∀ s₁, sys.assumptions th₁ → sys.init th₁ s₁ →
      ∃ p, prod.assumptions thP ∧ prod.init thP p ∧ π₁ p = s₁)
    (hinit₂ : ∀ p, prod.assumptions thP → prod.init thP p →
      sys.assumptions th₂ ∧ sys.init th₂ (π₂ p))
    (hfollow : ∀ p s₁', prod.reachable thP p → sys.next th₁ (π₁ p) s₁' →
      ∃ p', prod.next thP p p' ∧ π₁ p' = s₁')
    (hsound : ∀ p p', prod.reachable thP p → prod.next thP p p' →
      sys.next th₂ (π₂ p) (π₂ p'))
    {n : Nat} {s₁ : σ} (h : sys.reachableIn th₁ n s₁) :
    ∃ p, prod.reachable thP p ∧ π₁ p = s₁ ∧ sys.reachableIn th₂ n (π₂ p) := by
  let R := fun s₁ s₂ => ∃ p, prod.reachable thP p ∧ π₁ p = s₁ ∧ π₂ p = s₂
  have hinit : ∀ s₁, sys.assumptions th₁ → sys.init th₁ s₁ →
      sys.assumptions th₂ ∧ ∃ s₂, sys.init th₂ s₂ ∧ R s₁ s₂ := by
    intro s₁ has hi
    obtain ⟨p, hasP, hiP, rfl⟩ := hinit₁ s₁ has hi
    obtain ⟨has₂, hi₂⟩ := hinit₂ p hasP hiP
    exact ⟨has₂, π₂ p, hi₂, p, .init p hasP hiP, rfl, rfl⟩
  have hstep : ∀ s₁ s₂ s₁', R s₁ s₂ → sys.next th₁ s₁ s₁' →
      ∃ s₂', sys.next th₂ s₂ s₂' ∧ R s₁' s₂' := by
    rintro _ _ s₁' ⟨p, hp, rfl, rfl⟩ hn
    obtain ⟨p', hn', rfl⟩ := hfollow p s₁' hp hn
    exact ⟨π₂ p', hsound p p' hp hn', p', .step p p' hp hn', rfl, rfl⟩
  obtain ⟨_, h₂, p, hp, rfl, rfl⟩ := sys.reachableIn_simulate R hinit hstep h
  exact ⟨p, hp, rfl, h₂⟩

end RelationalTransitionSystem

/-- An enumerable transition system that tracks execution outcomes including
assertion failures. The `tr` function returns a set of labeled outcomes,
where each outcome can be a successful transition, an assertion failure,
or divergence.

Parameters:
- `ρ` - the type of the background theory (immutable state)
- `σ` - the type of the mutable state
- `ε` - the type of exceptions/assertion failure identifiers
- `l` - the type of transition labels
- `th` - the specific background theory this system operates under -/
structure EnumerableTransitionSystem
  (ρ : Type) (ρSet : outParam Type) [Std.Stream ρSet ρ]
  (σ : Type) (σSet : outParam Type) [Std.Stream σSet σ]
  (ε : Type)
  (l : outParam Type)
  (outcomeSet : Type) [Std.Stream outcomeSet (l × ExecutionOutcome ε σ)]
  (th : ρ)
  extends TransitionSystem ρ σ l where
  /-- The (enumerable) set of initial states -/
  initStates : σSet
  /-- The (enumerable) set of transition labels and execution outcomes.
  Each outcome may be a successful post-state, an assertion failure, or divergence. -/
  tr : ρ → σ → outcomeSet

attribute [grind] EnumerableTransitionSystem.initStates EnumerableTransitionSystem.tr

namespace EnumerableTransitionSystem

/-- Extract only successful transitions (ignoring assertion failures and divergence). -/
@[grind]
def next
  [Std.Stream ρSet ρ] [Std.Stream σSet σ] [Std.Stream outcomeSet (l × ExecutionOutcome ε σ)]
  [Membership (l × ExecutionOutcome ε σ) outcomeSet]
  (sys : EnumerableTransitionSystem ρ ρSet σ σSet ε l outcomeSet th) (s s' : σ) : Prop :=
  ∃ label, (label, ExecutionOutcome.success s') ∈ sys.tr th s

@[grind]
def toRelational
  [Std.Stream ρSet ρ] [Std.Stream σSet σ] [Std.Stream outcomeSet (l × ExecutionOutcome ε σ)]
  [Membership ρ ρSet] [Membership σ σSet] [Membership (l × ExecutionOutcome ε σ) outcomeSet]
  (sys : EnumerableTransitionSystem ρ ρSet σ σSet ε l outcomeSet th) :
  RelationalTransitionSystem ρ σ l
where
  assumptions := fun th' => th' = th
  init := fun _ st => st ∈ sys.initStates
  tr := fun th st label st' => (label, ExecutionOutcome.success st') ∈ sys.tr th st


/-- Reachability relation, indexed by background theory.
Only considers successful transitions (assertion failures don't lead to new reachable states). -/
@[grind]
inductive reachable
  [Std.Stream ρSet ρ] [Std.Stream σSet σ] [Std.Stream outcomeSet (l × ExecutionOutcome ε σ)]
  [Membership ρ ρSet] [Membership σ σSet] [Membership (l × ExecutionOutcome ε σ) outcomeSet]
  (sys : EnumerableTransitionSystem ρ ρSet σ σSet ε l outcomeSet th)
  : σ → Prop
where
  | init : ∀ (s : σ), s ∈ sys.initStates → sys.reachable s
  | step : ∀ (s s' : σ), sys.reachable s → sys.next s s' → sys.reachable s'

theorem reachable_equiv_relational
  [Std.Stream ρSet ρ] [Std.Stream σSet σ] [Std.Stream outcomeSet (l × ExecutionOutcome ε σ)]
  [Membership ρ ρSet] [Membership σ σSet] [Membership (l × ExecutionOutcome ε σ) outcomeSet]
  (sys : EnumerableTransitionSystem ρ ρSet σ σSet ε l outcomeSet th)
  :
  sys.reachable s ↔ (sys.toRelational.reachable th s) := by
  constructor
  · intro h
    induction h with
    | init s hinit =>
      exact RelationalTransitionSystem.reachable.init s rfl hinit
    | step s s' _ hnext ih =>
      exact RelationalTransitionSystem.reachable.step s s' ih hnext
  · intro h
    induction h with
    | init s _ hinit =>
      exact reachable.init s hinit
    | step s s' _ hnext ih =>
      exact reachable.step s s' ih hnext

end EnumerableTransitionSystem

end Veil
