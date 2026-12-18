module

public import Veil

/-!
`veil_trace_witness` proves `sat trace [n] { … }` theorems by replaying the
trace the solver finds. The kernel checks the trace, so the theorems do not
depend on the solver (no `sorryAx`), even though `veil.smt.trust` is true.
-/

set_option veil.smt.trust true

veil module TraceWitnessFlag

individual flag : Bool

#gen_state

after_init {
  flag := false
}

action set_flag {
  flag := true;
}

invariant ¬ flag

#gen_spec

sat trace [flag_in_1] {
  set_flag
  assert flag
} by veil_trace_witness

/-- info: 'TraceWitnessFlag.flag_in_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flag_in_1

/-- error: no such trace exists -/
#guard_msgs in
sat trace [flag_in_0] {
  assert flag
} by veil_trace_witness

-- The solver is asked from the main thread only.
/--
error: veil_trace_witness cannot ask the solver while TraceWitnessFlag.flag_by_hand is elaborated in parallel; use `set_option Elab.async false in` on the declaration
-/
#guard_msgs in
theorem flag_by_hand : ∃ (b : Bool), b = true := by veil_trace_witness

end TraceWitnessFlag

/-! Sorts, a module typeclass (`TotalOrder`, `Between`), and action arguments. -/
veil module TraceWitnessRing

type node
instantiate tot : TotalOrder node
instantiate btwn : Between node

open Between TotalOrder

relation leader : node → Bool
relation pending (id : node) (dst : node) : Bool

#gen_state

after_init {
  leader N := false
  pending M N := false
}

action send (n next : node) {
  require ∀ Z, n ≠ next ∧ ((Z ≠ n ∧ Z ≠ next) → btw n next Z)
  pending n next := true
}

action recv (sender n next : node) {
  require ∀ Z, n ≠ next ∧ ((Z ≠ n ∧ Z ≠ next) → btw n next Z)
  require pending sender n
  pending sender n := false
  if (sender = n) then
    leader n := true
  else
    if (le n sender) then
      pending sender next := true
}

safety [single_leader] leader N ∧ leader M → N = M

#gen_spec

-- The solver's `le` and `btw` are part of the witness: the instances are built from its model.
sat trace [two_sends_and_recv] {
  send
  send
  recv
} by veil_trace_witness

/--
info: 'TraceWitnessRing.two_sends_and_recv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms two_sends_and_recv

sat trace [leader_in_3] {
  any 3 actions
  assert (∃ l, leader l)
} by veil_trace_witness

/-- info: 'TraceWitnessRing.leader_in_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leader_in_3

end TraceWitnessRing

/-! Enum sorts, `pick`, theory fields and a `Nat` field. -/
veil module TraceWitnessEnum

enum switch_state = {on, off}
type node

individual state : switch_state
immutable individual boss : node
immutable relation allowed (n : node) : Bool
individual count : Nat
relation voted (n : node) : Bool

#gen_state

after_init {
  state := off
  count := 0
  voted N := false
}

action random_switch {
  let s ← pick switch_state
  state := s
}

action vote (n : node) {
  require allowed n
  require ¬ voted n
  voted n := true
  count := count + 1
}

#guard_msgs(drop warning) in
#gen_spec

sat trace [on_then_vote] {
  random_switch
  vote
  assert (state = on ∧ count = 1 ∧ voted boss)
} by veil_trace_witness

/-- info: 'TraceWitnessEnum.on_then_vote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms on_then_vote

sat trace [two_votes] {
  any 3 actions
  assert (count = 2 ∧ state = off)
} by veil_trace_witness

/-- info: 'TraceWitnessEnum.two_votes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_votes

end TraceWitnessEnum
