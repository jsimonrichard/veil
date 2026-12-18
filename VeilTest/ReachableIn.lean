module

public import Veil

/-! Step-counted reachability on a small transition system: a counter that
starts at `0` and either increments or stays put. -/

open Veil Veil.RelationalTransitionSystem

def counter : RelationalTransitionSystem Unit Nat Bool where
  assumptions _ := True
  init _ s := s = 0
  tr _ s inc s' := if inc then s' = s + 1 else s' = s

theorem counter_two_in_two : counter.reachableIn () 2 2 := by
  refine (counter.reachableIn_succ_iff () 1 2).2 ⟨1, ?_, true, rfl⟩
  refine (counter.reachableIn_succ_iff () 0 1).2 ⟨0, ?_, true, rfl⟩
  exact (counter.reachableIn_zero_iff () 0).2 ⟨trivial, rfl⟩

example : counter.reachable () 2 :=
  (counter.reachable_iff_exists_reachableIn () 2).2 ⟨2, counter_two_in_two⟩

/-- The same run, as a path of two steps from the initial state. -/
example : ∃ s₀, counter.assumptions () ∧ counter.init () s₀ ∧ counter.stepsIn () s₀ 2 2 :=
  (counter.reachableIn_iff_stepsIn () 2 2).1 counter_two_in_two

/-- A path of `k` steps raises the counter by at most `k`, from any state. -/
theorem counter_stepsIn_le {s k s' : Nat} (h : counter.stepsIn () s k s') : s' ≤ s + k := by
  induction h with
  | refl => omega
  | step k s s₁ s₂ hn _ ih =>
    obtain ⟨inc, htr⟩ := hn
    cases inc <;> simp [counter] at htr <;> omega

/-- So a state reached in `k` steps is at most `k`. -/
example (k s : Nat) (h : counter.reachableIn () k s) : s ≤ k := by
  obtain ⟨s₀, -, hinit, hs⟩ := (counter.reachableIn_iff_stepsIn () k s).1 h
  simp [counter] at hinit
  have := counter_stepsIn_le hs
  omega

/-- A path of two steps, as the states it visits, then stutters that stay in its last state. -/
example : ∃ f : Nat → Nat, f 0 = 0 ∧ (∀ i < 2, counter.next () (f i) (f (i + 1))) ∧
    ∀ m, 2 ≤ m → f m = 2 := by
  obtain ⟨s₀, -, hinit, hs⟩ := (counter.reachableIn_iff_stepsIn () 2 2).1 counter_two_in_two
  simp [counter] at hinit
  subst hinit
  exact counter.stepsIn_padded () hs

/-- The same run as a list of steps. -/
example : ∃ (s₀ : Nat) (steps : ModelChecker.StepList Nat Bool), counter.assumptions () ∧
    counter.init () s₀ ∧ steps.length = 2 ∧ ModelChecker.StepList.validFrom counter () s₀ steps ∧
    ModelChecker.StepList.lastFrom s₀ steps = 2 :=
  (ModelChecker.reachableIn_iff_validFrom counter () 2 2).1 counter_two_in_two

/-! Lock-step simulation between two theories: a counter that starts at its theory `th`. Runs from
`0` and from `5` take the same steps, so the states stay `5` apart. -/

def startAt : RelationalTransitionSystem Nat Nat Bool where
  assumptions _ := True
  init th s := s = th
  tr _ s inc s' := if inc then s' = s + 1 else s' = s

theorem startAt_shift {n s : Nat} (h : startAt.reachableIn 0 n s) :
    ∃ t, startAt.reachableIn 5 n t ∧ t = s + 5 := by
  refine startAt.reachableIn_simulate (fun s t => t = s + 5) ?_ ?_ h
  · intro s _ hs
    exact ⟨trivial, s + 5, by simp_all [startAt], rfl⟩
  · rintro s t s' rfl ⟨inc, hinc⟩
    refine ⟨s' + 5, ⟨inc, ?_⟩, rfl⟩
    cases inc <;> simp_all [startAt] <;> omega

/-! The same simulation through a product: `pair` runs two copies of `startAt` that take the same
step, from `th.1` and from `th.2`. Each copy is seen through a projection of the pair. -/

def pair : RelationalTransitionSystem (Nat × Nat) (Nat × Nat) Bool where
  assumptions _ := True
  init th p := p = th
  tr _ p inc p' := if inc then p' = (p.1 + 1, p.2 + 1) else p' = p

/-- The copies stay `th.2 - th.1` apart in every reachable state of the product. -/
theorem pair_apart {p : Nat × Nat} (h : pair.reachable (0, 5) p) : p.2 = p.1 + 5 := by
  induction h with
  | init p _ hinit => simp_all [pair]
  | step p p' _ hn ih =>
    obtain ⟨inc, htr⟩ := hn
    cases inc <;> simp_all [pair]

theorem startAt_shift_product {n s : Nat} (h : startAt.reachableIn 0 n s) :
    ∃ t, startAt.reachableIn 5 n t ∧ t = s + 5 := by
  obtain ⟨p, hp, rfl, h₂⟩ := startAt.reachableIn_simulate_product pair (0, 5) (th₁ := 0) (th₂ := 5)
    Prod.fst Prod.snd
    (fun s _ hs => ⟨(s, 5), trivial, by simp_all [startAt, pair], rfl⟩)
    (fun p _ hp => ⟨trivial, by simp_all [startAt, pair]⟩)
    (fun p s' _ ⟨inc, htr⟩ =>
      ⟨if inc then (p.1 + 1, p.2 + 1) else p, ⟨inc, by cases inc <;> simp [pair]⟩,
        by cases inc <;> simp_all [startAt]⟩)
    (fun p p' _ ⟨inc, htr⟩ => ⟨inc, by cases inc <;> simp_all [startAt, pair]⟩)
    h
  exact ⟨p.2, h₂, pair_apart hp⟩
