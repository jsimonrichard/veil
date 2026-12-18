module

public import Veil

/-!
`veil_bmc` proves trace theorems with the solver `veil.solver` names. With
`grind`, the proof needs no trust in SMT. Queries that read a trace or a
counterexample from the solver's model still use SMT.
-/

set_option veil.smt.trust true

veil module TraceSolver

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

set_option veil.solver "grind" in
unsat trace [no_flag_in_0] {
  assert flag
} by veil_bmc

-- No `sorryAx`: `grind` needs no trust.
/-- info: 'TraceSolver.no_flag_in_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_flag_in_0

-- The automatic check of a `sat trace` reads the trace from SMT's model, whatever `veil.solver` says.
#guard_msgs(drop info) in
set_option veil.solver "grind" in
sat trace {
  set_flag
  assert flag
}

-- The search asks SMT; `flag_set_minimal` is proved again with `veil.solver`.
#guard_msgs(drop info) in
set_option veil.solver "grind+smt" in
sat trace [flag_set] minimal {
  any actions
  assert flag
}

/--
info: 'TraceSolver.flag_set_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms flag_set_minimal

/--
error: no trace has fewer than 1 step in `any actions`, but `veil_bmc` with `veil.solver` custom could not prove it: Custom solver is not specified
ActionTag : Type
__veil_tag.set_flag : ActionTag
__veil_tag.distinct : distinctN [__veil_tag.set_flag]
__veil_tag.complete : ∀ (__veil_x : ActionTag), __veil_x = __veil_tag.set_flag
st0.flag : Bool
⊢ ¬(false = st0.flag ∧ st0.flag = true)
-/
#guard_msgs in
set_option veil.solver "custom" in
sat trace [flag_set_custom] minimal {
  any actions
  assert flag
}

end TraceSolver
