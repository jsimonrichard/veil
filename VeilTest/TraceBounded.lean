module

public import Veil

/-!
`any n or fewer actions` is a segment of at most `n` steps, as many as the solver picks. A trace can
have several, between assertions, and needs no `veil.trace.maxSteps`. With `minimal`, the trace is
the shortest in all its segments together.
-/

veil module TraceBounded

individual stage : Nat

#gen_state

after_init {
  stage := 0
}

action advance {
  require stage < 5
  stage := stage + 1
}

-- A step that changes nothing, so traces can be longer than the stages they climb.
action wait {
  stage := stage
}

#guard_msgs(drop warning) in
#gen_spec

/--
info: Found a trace with 2 steps in `any 3 or fewer actions`, and none shorter (two_stages_minimal). Solver queries: 2, unsatisfiable: 1.
  State 0 (via init):
    stage = 0
  State 1 (via advance):
    stage = 1
  State 2 (via advance):
    stage = 2
Re-check with:
sat trace [two_stages] {
  advance
  advance
  assert (stage = 2)
}
-/
#guard_msgs in
sat trace [two_stages] minimal {
  any 3 or fewer actions
  assert (stage = 2)
}

/-- info: 'TraceBounded.two_stages_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_stages_minimal

-- Each segment stutters only at its own end: the first takes one step of two, the second all three
-- of its slots. Stutters chained across the assertion would forbid this trace.
/--
info: Found a trace with 4 steps in its `any` lines, and none shorter (split_minimal). Solver queries: 2, unsatisfiable: 1.
  State 0 (via init):
    stage = 0
  State 1 (via advance):
    stage = 1
  State 2 (via advance):
    stage = 2
  State 3 (via advance):
    stage = 3
  State 4 (via advance):
    stage = 4
Re-check with:
sat trace [split] {
  advance
  assert (stage = 1)
  advance
  advance
  advance
  assert (stage = 4)
}
-/
#guard_msgs in
sat trace [split] minimal {
  any 2 or fewer actions
  assert (stage = 1)
  any 3 or fewer actions
  assert (stage = 4)
}

-- The shortest over both segments together: the minimality query bounds their steps in all.
/--
info: Found a trace with 3 steps in its `any` lines, and none shorter (total_minimal). Solver queries: 2, unsatisfiable: 1.
  State 0 (via init):
    stage = 0
  State 1 (via advance):
    stage = 1
  State 2 (via advance):
    stage = 2
  State 3 (via advance):
    stage = 3
Re-check with:
sat trace [total] {
  advance
  assert (stage ≥ 1)
  advance
  advance
  assert (stage = 3)
}
-/
#guard_msgs in
sat trace [total] minimal {
  any 3 or fewer actions
  assert (stage ≥ 1)
  any 3 or fewer actions
  assert (stage = 3)
}

/-- info: 'TraceBounded.total_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms total_minimal

/--
info: No trace with `any 2 or fewer actions` (too_slow).
-/
#guard_msgs in
unsat trace [too_slow] {
  any 2 or fewer actions
  assert (stage = 3)
}

/-- info: 'TraceBounded.too_slow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms too_slow

/--
error: Counterexample with 2 steps in its `any` lines, the shortest. Solver queries: 2, unsatisfiable: 1.
  State 0 (via init):
    stage = 0
  State 1 (via advance):
    stage = 1
  State 2 (via advance):
    stage = 2
Re-check with:
sat trace {
  advance
  assert (stage = 1)
  advance
  assert (stage = 2)
}
-/
#guard_msgs in
unsat trace minimal {
  any 3 or fewer actions
  assert (stage = 1)
  any 3 or fewer actions
  assert (stage = 2)
}

/--
error: any 0 or fewer actions: n must be >= 1
-/
#guard_msgs in
sat trace {
  any 0 or fewer actions
  assert (stage = 0)
}

end TraceBounded
