module

public import Veil

/-! # Timing non-interference

Definitions shared by `TimingLeak.lean` (a cache whose timing leaks a secret) and
`TimingFixed.lean` (the same cache, fixed), for any transition system `sys`: an event `retired`
happens after a number of steps, and two theories related by `lowTh` must see it after the same
least number of steps.

`timingNI_of_transfer` proves non-interference when each related theory sees the event after every
number of steps the other does. `timingNI_of_simulation` provides that from a lock-step simulation
(`RelationalTransitionSystem.reachableIn_simulate`): a relation `R` between the states of two
related theories that their initial states satisfy, that each step keeps, and under which the event
happens in both or in neither.
-/

@[expose] public section

namespace Timing

open Veil

variable {ρ σ l : Type} (sys : RelationalTransitionSystem ρ σ l) (retired : ρ → σ → Prop)

/-- Some run of `n` steps reaches a state where the event has happened. -/
def retiresIn (th : ρ) (n : Nat) : Prop := ∃ s, sys.reachableIn th n s ∧ retired th s

/-- The event happens after `n` steps, and after no fewer. -/
def latencyIs (th : ρ) (n : Nat) : Prop :=
  retiresIn sys retired th n ∧ ∀ k < n, ¬ retiresIn sys retired th k

/-- Timing non-interference: two theories related by `lowTh` (they agree on everything but the
secret), whose initial states an observer cannot tell apart (`low`), see the event after the same
number of steps. -/
def timingNI (lowTh : ρ → ρ → Prop) (low : σ → σ → Prop) : Prop :=
  ∀ th₁ th₂, lowTh th₁ th₂ → (∀ s₁ s₂, sys.init th₁ s₁ → sys.init th₂ s₂ → low s₁ s₂) →
    ∀ n₁ n₂, latencyIs sys retired th₁ n₁ → latencyIs sys retired th₂ n₂ → n₁ = n₂

/-- Timing non-interference holds when each of two related theories sees the event after every
number of steps the other does: the least numbers of steps are then equal. -/
theorem timingNI_of_transfer (lowTh : ρ → ρ → Prop) (low : σ → σ → Prop)
    (hsymm : ∀ th₁ th₂, lowTh th₁ th₂ → lowTh th₂ th₁)
    (transfer : ∀ th₁ th₂, lowTh th₁ th₂ → ∀ n,
      retiresIn sys retired th₁ n → retiresIn sys retired th₂ n) :
    timingNI sys retired lowTh low := by
  intro th₁ th₂ hlow _ n₁ n₂ ⟨h₁, hmin₁⟩ ⟨h₂, hmin₂⟩
  have : ¬ n₁ < n₂ := fun hlt => hmin₂ n₁ hlt (transfer th₁ th₂ hlow n₁ h₁)
  have : ¬ n₂ < n₁ := fun hlt => hmin₁ n₂ hlt (transfer th₂ th₁ (hsymm th₁ th₂ hlow) n₂ h₂)
  omega

/-- A lock-step simulation between related theories that keeps the event proves timing
non-interference, whatever the observer sees of the initial states. -/
theorem timingNI_of_simulation (lowTh : ρ → ρ → Prop) (low : σ → σ → Prop) (R : σ → σ → Prop)
    (hsymm : ∀ th₁ th₂, lowTh th₁ th₂ → lowTh th₂ th₁)
    (hinit : ∀ th₁ th₂, lowTh th₁ th₂ → ∀ s₁, sys.assumptions th₁ → sys.init th₁ s₁ →
      sys.assumptions th₂ ∧ ∃ s₂, sys.init th₂ s₂ ∧ R s₁ s₂)
    (hstep : ∀ th₁ th₂, lowTh th₁ th₂ → ∀ s₁ s₂ s₁', R s₁ s₂ → sys.next th₁ s₁ s₁' →
      ∃ s₂', sys.next th₂ s₂ s₂' ∧ R s₁' s₂')
    (hretired : ∀ th₁ th₂, lowTh th₁ th₂ → ∀ s₁ s₂, R s₁ s₂ → retired th₁ s₁ → retired th₂ s₂) :
    timingNI sys retired lowTh low :=
  timingNI_of_transfer sys retired lowTh low hsymm fun th₁ th₂ hlow _ ⟨s₁, hr, hret⟩ =>
    have ⟨s₂, hr₂, hR⟩ :=
      sys.reachableIn_simulate R (hinit th₁ th₂ hlow) (hstep th₁ th₂ hlow) hr
    ⟨s₂, hr₂, hretired th₁ th₂ hlow s₁ s₂ hR hret⟩

end Timing

end
