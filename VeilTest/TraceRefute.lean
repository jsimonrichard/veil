module

public import Veil

/-!
`unsat trace [n] { … any actions … }` asks one query with `any actions`
unrolled to `veil.trace.maxSteps` slots, each a step or a stutter: no trace of
any length up to that bound reaches the assertions. The theorem `n` states it.
A counterexample is reported, and with `minimal` shortened to the shortest.
-/

veil module TraceRefute

individual stage : Nat
individual flag : Bool

#gen_state

after_init {
  stage := 0
  flag := false
}

action advance {
  require stage < 2
  stage := stage + 1
}

action set_flag {
  require stage = 2
  flag := true
}

#guard_msgs(drop warning) in
#gen_spec

/-- info: No trace with at most 4 steps in `any actions` (stage_below_3). -/
#guard_msgs in
set_option veil.trace.maxSteps 4 in
unsat trace [stage_below_3] {
  any actions
  assert (stage = 3)
}

/--
info: TraceRefute.stage_below_3 (ActionTag : Type) (__veil_tag : ActionTag_EnumClass ActionTag)
  (_tr1_tag _tr2_tag _tr3_tag _tr4_tag : ActionTag) (_tr1_stutter _tr2_stutter _tr3_stutter _tr4_stutter : Bool)
  (th : Theory) (st0 st1 st2 st3 st4 : State FieldAbstractType) : ¬((⋯ ∧ ⋯) ∧ ⋯ ∧ ⋯)
-/
#guard_msgs in
set_option pp.deepTerms false in
set_option pp.deepTerms.threshold 2 in
#check stage_below_3

/-- info: 'TraceRefute.stage_below_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stage_below_3

-- The flag can be set, but not before the third step.
/--
error: Counterexample with 3 steps in `any actions`, the shortest. Solver queries: 2, unsatisfiable: 1.
  State 0 (via init):
    stage = 0
    flag = false
  State 1 (via advance):
    stage = 1
    flag = false
  State 2 (via advance):
    stage = 2
    flag = false
  State 3 (via set_flag):
    stage = 2
    flag = true
Re-check with:
sat trace {
  advance
  advance
  set_flag
  assert flag
}
-/
#guard_msgs in
set_option veil.trace.maxSteps 4 in
unsat trace [flag_never_set] minimal {
  any actions
  assert flag
}

/-- error: Unknown identifier `flag_never_set` -/
#guard_msgs in
#check flag_never_set

-- A prefix before `any actions`: from a state with the flag set, it stays set.
/-- info: No trace with at most 3 steps in `any actions` (flag_stays). -/
#guard_msgs in
set_option veil.trace.maxSteps 3 in
unsat trace [flag_stays] {
  advance
  advance
  set_flag
  any actions
  assert (¬ flag)
}

end TraceRefute
