module

public import Veil.Core.Tools.ModelChecker.TransitionSystem

/-! # Lemmas for the reachability statements of trace queries

The solver is asked an unrolled trace query: each `any actions` segment is a run of slots, each a
step by some action (given by its tag and arguments) or a stutter, with the stutters last. The
theorems a trace command adds are stated over `RelationalTransitionSystem.reachableIn` and
`RelationalTransitionSystem.stepsIn` instead (see `Veil/Core/Tools/ModelChecker/Symbolic/TraceLang.lean`).
The proofs that connect the two use these lemmas. -/

@[expose] public section

namespace Veil.TraceReachability
open RelationalTransitionSystem

variable {ρ σ l : Type} {sys : RelationalTransitionSystem ρ σ l} {th : ρ}

/-- Slot `p` of the slots that unroll a path of `k` steps (`f` as `stepsIn_padded` gives it): a step
from `a` to `b` while `p < k`, and a stutter after. -/
theorem padded_slot {f : Nat → σ} {k : Nat} {s' : σ}
    (hsteps : ∀ i < k, sys.next th (f i) (f (i + 1))) (hend : ∀ m, k ≤ m → f m = s')
    (p : Nat) {a b : σ} (ha : a = f p) (hb : b = f (p + 1)) :
    (decide (k ≤ p) = false → sys.next th a b) ∧ (decide (k ≤ p) = true → b = a) := by
  subst ha hb
  constructor
  · intro h; exact hsteps p (by simpa using h)
  · intro h
    have := of_decide_eq_true h
    rw [hend p this, hend (p + 1) (by omega)]

/-- The stutters of a segment come last. -/
theorem stutter_succ {k p : Nat} (h : decide (k ≤ p) = true) : decide (k ≤ p + 1) = true :=
  decide_eq_true (Nat.le_succ_of_le (of_decide_eq_true h))

/-- The steps among the first `S` slots that unroll a path of `k` steps. -/
def slotSteps (k : Nat) : Nat → Nat
  | 0 => 0
  | S + 1 => slotSteps k S + (if decide (k ≤ S) = true then 0 else 1)

theorem slotSteps_eq {k S : Nat} (h : k ≤ S) : slotSteps k S = k := by
  induction S with
  | zero => simp [slotSteps]; omega
  | succ S ih =>
    by_cases hk : k ≤ S
    · simp [slotSteps, ih hk, hk]
    · have : k = S + 1 := by omega
      subst this
      have : slotSteps (S + 1) S = S := by
        clear h hk ih
        suffices ∀ T, T ≤ S → slotSteps (S + 1) T = T from this S (Nat.le_refl S)
        intro T hT
        induction T with
        | zero => rfl
        | succ T ihT => simp [slotSteps, ihT (by omega)]; omega
      simp [slotSteps, this]

end Veil.TraceReachability
