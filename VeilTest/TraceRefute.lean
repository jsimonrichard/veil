module

public import Veil

/-!
`unsat trace [n] { … any actions … }` asks one query with `any actions`
unrolled to `veil.trace.maxSteps` slots, each a step or a stutter: no trace of
any length up to that bound reaches the assertions. The theorem `n` states it.
A counterexample is reported, shortened to the shortest unless
`veil.trace.findShortestCounterexample` is false.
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
unsat trace [flag_never_set] {
  any actions
  assert flag
}

/-- error: Unknown identifier `flag_never_set` -/
#guard_msgs in
#check flag_never_set

-- Without shortening: the first counterexample the solver gives, from a single query. At most 3
-- steps leaves only the 3-step one.
/--
error: Counterexample with 3 steps in `any actions`. Solver queries: 1, unsatisfiable: 0.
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
set_option veil.trace.findShortestCounterexample false in
set_option veil.trace.maxSteps 3 in
unsat trace {
  any actions
  assert flag
}

/--
error: `minimal` applies to `sat trace`; a failing `unsat trace` reports the shortest counterexample unless `veil.trace.findShortestCounterexample` is false
-/
#guard_msgs in
unsat trace minimal {
  any 3 or fewer actions
  assert flag
}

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

-- A trace with no proof ends at its `}`: the `set_option … in` command after it is not read as
-- its proof. (Neither command may be wrapped in `#guard_msgs` for this to test anything; the
-- second logs only an info message, and fails to parse if the first takes it as a proof.)
/-- info: No trace with at most 2 steps in `any actions`. -/
#guard_msgs in
set_option veil.trace.maxSteps 2 in
unsat trace {
  any actions
  assert flag
}
set_option veil.trace.maxSteps 2 in
unsat trace {
  any actions
  assert flag
}

-- A fixed-length `unsat trace` that fails reports a counterexample, not a safety
-- violation: the claim refuted here is not a safety property.
/--
error: Counterexample found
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
-/
#guard_msgs in
unsat trace {
  advance
  advance
  set_flag
  assert flag
}

end TraceRefute
