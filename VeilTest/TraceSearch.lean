module

public import Veil

/-!
`sat trace [n] minimal { … any actions … }` searches for the length of the
`any actions` segment, adds `n` (a trace of that length exists, replayed in the
kernel) and `n_minimal` (no trace has a shorter segment, from one unsatisfiable
query).
-/

veil module TraceSearchFlag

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

/--
info: Found a trace with 1 step in `any actions`, and none shorter (flag_set_minimal). Solver queries: 2, unsatisfiable: 1.
  State 0 (via init):
    flag = false
  State 1 (via set_flag):
    flag = true
Re-check with:
sat trace [flag_set] {
  set_flag
  assert flag
}
---
trace: [veil.trace.search] at most 8 steps: a trace with 1
[veil.trace.search] at most 0 steps: no trace
[veil.trace.search] 2 queries, 1 unsatisfiable
-/
#guard_msgs in
set_option trace.veil.trace.search true in
sat trace [flag_set] minimal {
  any actions
  assert flag
}

/-- info: 'TraceSearchFlag.flag_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flag_set

/--
info: 'TraceSearchFlag.flag_set_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms flag_set_minimal

-- `veil.trace.shrink "linear"` asks for one step fewer each time.
#guard_msgs(drop info) in
set_option veil.trace.shrink "linear" in
sat trace [flag_set_linear] minimal {
  any actions
  assert flag
}

/-- error: veil.trace.shrink is "fast"; its values are "binary" and "linear" -/
#guard_msgs in
set_option veil.trace.shrink "fast" in
sat trace minimal {
  any actions
  assert flag
}

-- Without `minimal`, only the existence theorem is added.
#guard_msgs(drop info) in
sat trace [flag_set_again] {
  any actions
  assert flag
}

#guard_msgs(drop info) in
#check flag_set_again

/-- error: Unknown identifier `flag_set_again_minimal` -/
#guard_msgs in
#check flag_set_again_minimal

/--
error: no trace with at most 4 steps in `any actions` exists; raise `veil.trace.maxSteps` to search further
-/
#guard_msgs in
set_option veil.trace.maxSteps 4 in
sat trace {
  any actions
  assert (flag ∧ ¬ flag)
}

/-- error: `minimal` needs an `any actions` or `any n or fewer actions` line -/
#guard_msgs in
sat trace [no_segment] minimal {
  set_flag
}

-- Two `any actions` lines are two segments, each of at most `veil.trace.maxSteps` steps.
/--
info: Found a trace with 1 step in its `any` lines, and none shorter (two_segments_minimal). Solver queries: 2, unsatisfiable: 1.
  State 0 (via init):
    flag = false
  State 1 (via set_flag):
    flag = true
Re-check with:
sat trace [two_segments] {
  assert (¬flag)
  set_flag
  assert flag
}
-/
#guard_msgs in
set_option veil.trace.maxSteps 2 in
sat trace [two_segments] minimal {
  any actions
  assert (¬ flag)
  any actions
  assert flag
}

/--
error: a trace with `any actions`, `any n or fewer actions` or `for` proves its own theorems; remove the proof
-/
#guard_msgs in
sat trace [with_proof] {
  any actions
  assert flag
} by sorry

/--
error: the query for at most 8 steps failed: the solver found a trace, but it could not be read from the model: injected failure, veil.trace.debug.failDecode
-/
#guard_msgs in
set_option veil.trace.debug.failDecode true in
sat trace {
  any actions
  assert flag
}

end TraceSearchFlag

/-! The target is reached in two steps, after which no action is enabled. A query
for exactly eight steps would find nothing; stutter slots make it "at most eight". -/
veil module TraceSearchDeadlock

individual stage : Nat

#gen_state

after_init {
  stage := 0
}

action advance {
  require stage < 2
  stage := stage + 1
}

#guard_msgs(drop warning) in
#gen_spec

/--
info: Found a trace with 2 steps in `any actions`, and none shorter (stage_two_minimal). Solver queries: 2, unsatisfiable: 1.
  State 0 (via init):
    stage = 0
  State 1 (via advance):
    stage = 1
  State 2 (via advance):
    stage = 2
Re-check with:
sat trace [stage_two] {
  advance
  advance
  assert (stage = 2)
}
-/
#guard_msgs in
sat trace [stage_two] minimal {
  any actions
  assert (stage = 2)
}

end TraceSearchDeadlock

/-! The statement of `_minimal`: two slots (at most two steps), each a stutter
(`_tr{i}_stutter = true`, the state is kept) or a step by any action, with the
stutters last. -/
veil module TraceSearchDetour

individual stage : Nat

#gen_state

after_init {
  stage := 0
}

action advance {
  stage := stage + 1
}

action idle {
  pure ()
}

#guard_msgs(drop warning) in
#gen_spec

#guard_msgs(drop info) in
sat trace [stage_three] minimal {
  any actions
  assert (stage = 3)
}

/--
info: TraceSearchDetour.stage_three_minimal (ActionTag : Type) (__veil_tag : ActionTag_EnumClass ActionTag)
  (_tr1_tag _tr2_tag : ActionTag) (_tr1_stutter _tr2_stutter : Bool) (th : Theory)
  (st0 st1 st2 : State FieldAbstractType) :
  ¬((relationalTransitionSystem.assumptions th ∧ relationalTransitionSystem.init th st0) ∧
      (_tr1_stutter = true ∧ st1 = st0 ∨
          _tr1_stutter = false ∧
            (_tr1_tag = ActionTag_EnumClass.advance ∧
                relationalTransitionSystem.tr th st0 (veil_term% Label.advance) st1 ∨
              _tr1_tag = ActionTag_EnumClass.idle ∧ relationalTransitionSystem.tr th st0 (veil_term% Label.idle) st1)) ∧
        (_tr2_stutter = true ∧ st2 = st1 ∨
            _tr2_stutter = false ∧
              (_tr2_tag = ActionTag_EnumClass.advance ∧
                  relationalTransitionSystem.tr th st1 (veil_term% Label.advance) st2 ∨
                _tr2_tag = ActionTag_EnumClass.idle ∧
                  relationalTransitionSystem.tr th st1 (veil_term% Label.idle) st2)) ∧
          (_tr1_stutter = true → _tr2_stutter = true) ∧
            (fun th st =>
                Theory.casesOn (readFrom th)
                  (State.casesOn (getFrom st) fun stage_conc =>
                    let stage := FieldRepresentation.get stage_conc;
                    let χ := FieldAbstractType;
                    stage = 3))
              th st2)
-/
#guard_msgs in
#check stage_three_minimal

end TraceSearchDetour

/-! Minima are taken over every theory the assertions allow. With the immutable
`fast` pinned, each value gives its own minimum (1 and 2); left open, the
smaller one. -/
veil module TraceSearchTheories

immutable individual fast : Bool
individual stage : Nat

#gen_state

after_init {
  stage := 0
}

action advance {
  if fast then
    stage := stage + 2
  else
    stage := stage + 1
}

#guard_msgs(drop warning) in
#gen_spec

/--
info: Found a trace with 1 step in `any actions`, and none shorter (fast_minimal). Solver queries: 2, unsatisfiable: 1.
  Theory:
    fast = true
  State 0 (via init):
    stage = 0
  State 1 (via advance):
    stage = 2
Re-check with:
sat trace [fast] {
  assert fast
  advance
  assert (stage ≥ 2)
}
-/
#guard_msgs in
sat trace [fast] minimal {
  assert fast
  any actions
  assert (stage ≥ 2)
}

/--
info: Found a trace with 2 steps in `any actions`, and none shorter (slow_minimal). Solver queries: 2, unsatisfiable: 1.
  Theory:
    fast = false
  State 0 (via init):
    stage = 0
  State 1 (via advance):
    stage = 1
  State 2 (via advance):
    stage = 2
Re-check with:
sat trace [slow] {
  assert (¬fast)
  advance
  advance
  assert (stage ≥ 2)
}
-/
#guard_msgs in
sat trace [slow] minimal {
  assert (¬ fast)
  any actions
  assert (stage ≥ 2)
}

/--
info: Found a trace with 1 step in `any actions`, and none shorter (either_minimal). Solver queries: 2, unsatisfiable: 1.
  Theory:
    fast = true
  State 0 (via init):
    stage = 0
  State 1 (via advance):
    stage = 2
Re-check with:
sat trace [either] {
  advance
  assert (stage ≥ 2)
}
-/
#guard_msgs in
sat trace [either] minimal {
  any actions
  assert (stage ≥ 2)
}

end TraceSearchTheories

/-! The solver's first trace can be longer than the shortest: here it finds a
leader after 8 steps. One step fewer still has a trace, so the search halves
the gap from then on, until no trace of 2 steps exists. -/
veil module TraceSearchRing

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

/-
The ring is symmetric, so the solver may return the trace led by either node;
which one it picks changes with unrelated changes to the solver or encoding.
The inner `#guard_msgs` checks only the part of the result that does not depend
on that choice (length, minimality theorem, query counts, instantiation), and
passes the search trace through to the outer one, which checks it exactly.
-/
/--
trace: [veil.trace.search] at most 8 steps: a trace with 8
[veil.trace.search] at most 7 steps: a trace with 7
[veil.trace.search] at most 3 steps: a trace with 3
[veil.trace.search] at most 1 steps: no trace
[veil.trace.search] at most 2 steps: no trace
[veil.trace.search] 5 queries, 2 unsatisfiable
-/
#guard_msgs in
/--
info: Found a trace with 3 steps in `any actions`, and none shorter (leader_elected_minimal). Solver queries: 5, unsatisfiable: 2.
  Instantiation:
    node = Fin 2
-/
#guard_msgs (info, substring := true) in
set_option trace.veil.trace.search true in
sat trace [leader_elected] minimal {
  any actions
  assert (∃ l, leader l)
}

/--
info: 'TraceSearchRing.leader_elected_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leader_elected_minimal

end TraceSearchRing
