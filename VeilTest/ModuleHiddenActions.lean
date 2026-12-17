module

public import Veil

/-! # Compositions that call their isolates' actions

An isolate's actions are procedures of the composition unless the isolate is
`external`. The composition's own actions then decide how the isolates' steps
line up; here, one action steps two counters together. -/

set_option veil.smt.trust false
set_option veil.printCounterexamples false

veil module LockstepCounter
param limit : Nat
individual value : Nat
after_init { value := 0 }
action increment {
  require value < limit
  value := value + 1
}
invariant [bounded] value ≤ limit
#gen_spec
end LockstepCounter

/-! The isolates' actions are not actions of the composition, so the only step
is `step`, and the two counters stay equal. `step` restates the guards of the
actions it calls. -/
veil module LockstepPair
isolate a : LockstepCounter (limit := 3)
isolate b : LockstepCounter (limit := 3)

action step {
  require a.value < 3
  require b.value < 3
  a.increment
  b.increment
}

invariant [same] a.value = b.value
#gen_spec
/--
info: Initialization must establish the invariant:
  doesNotThrow ... ✅
  inst_1_a__invariant__bounded ... ✅
  inst_1_b__invariant__bounded ... ✅
  same ... ✅
The following set of actions must preserve the invariant and successfully terminate:
  inst_1_a__initializer
    frame ... ✅
  step
    doesNotThrow ... ✅
    inst_1_a__invariant__bounded ... ✅
    inst_1_b__invariant__bounded ... ✅
    same ... ✅
  inst_1_b__initializer
    frame ... ✅
  inst_1_b__procedure__increment
    frame ... ✅
  inst_1_a__procedure__increment
    frame ... ✅
-/
#guard_msgs in
#check_invariants
end LockstepPair

/-! Without the restated guards, a called action's `require` is a proof
obligation of `step` that does not hold. -/
veil module LockstepUnguarded
isolate a : LockstepCounter (limit := 3)

action step {
  a.increment
}

/-- warning: This assertion can fail even if the module's invariants hold when `step` starts. -/
#guard_msgs in
#gen_spec
/--
error: Initialization must establish the invariant:
  doesNotThrow ... ✅
  inst_1_a__invariant__bounded ... ✅
The following set of actions must preserve the invariant and successfully terminate:
  inst_1_a__initializer
    frame ... ✅
  step
    doesNotThrow ... ❌
    inst_1_a__invariant__bounded ... ✅
  inst_1_a__procedure__increment
    frame ... ✅
-/
#guard_msgs in
#check_invariants
end LockstepUnguarded

/-! With `external`, each counter's `increment` stays an action of the
composition and interleaves with the other, so the counters can differ. -/
veil module LockstepExternal
isolate a : LockstepCounter (limit := 3) external
isolate b : LockstepCounter (limit := 3) external

invariant [same] a.value = b.value
#gen_spec
/--
error: Initialization must establish the invariant:
  doesNotThrow ... ✅
  inst_1_a__invariant__bounded ... ✅
  inst_1_b__invariant__bounded ... ✅
  same ... ✅
The following set of actions must preserve the invariant and successfully terminate:
  inst_1_a__initializer
    frame ... ✅
  inst_1_b__initializer
    frame ... ✅
  inst_1_b__procedure__increment
    doesNotThrow ... ✅
    frame ... ✅
    inst_1_a__invariant__bounded ... ✅
    inst_1_b__invariant__bounded ... ✅
    same ... ❌
  inst_1_a__procedure__increment
    doesNotThrow ... ✅
    frame ... ✅
    inst_1_a__invariant__bounded ... ✅
    inst_1_b__invariant__bounded ... ✅
    same ... ❌
-/
#guard_msgs in
#check_invariants
end LockstepExternal

/-! A `transition` action has no body to call, so it cannot be a procedure of
the composition: its isolate must be `external`. -/
veil module HiddenTransition
individual flag : Bool
after_init { flag := false }
transition flip {
  flag' = !flag
}
#guard_msgs(drop warning) in
#gen_spec
end HiddenTransition

veil module HiddenTransitionUse
isolate a : HiddenTransition
/--
error: a `transition` action cannot be called as a procedure, so it can only be part of an `external` isolate; declare the isolate `external`, or write the action with `action`
-/
#guard_msgs in
#gen_spec
end HiddenTransitionUse
