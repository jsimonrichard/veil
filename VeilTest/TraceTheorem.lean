module

public import Veil

/-!
Named trace commands (`sat trace [n] { … }` and `unsat trace [n] { … }`, with
or without a proof `by tac`) add a theorem `n`. These tests record the
statements of those theorems and the axioms their proofs use.
-/

veil module TraceTheorem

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

/-! ## `unsat trace … by veil_bmc` -/

unsat trace [no_flag_in_0] {
  assert flag
} by veil_bmc

/--
info: TraceTheorem.no_flag_in_0 (ActionTag : Type) (__veil_tag : ActionTag_EnumClass ActionTag) (th : Theory)
  (st0 : State FieldAbstractType) :
  ¬((relationalTransitionSystem.assumptions th ∧ relationalTransitionSystem.init th st0) ∧
      (fun th st =>
          Theory.casesOn (readFrom th)
            (State.casesOn (getFrom st) fun flag_conc =>
              have flag := FieldRepresentation.get flag_conc;
              have χ := FieldAbstractType;
              flag = true))
        th st0)
-/
#guard_msgs in
#check no_flag_in_0

-- `VeilTest` sets `veil.smt.trust false`, so the solver's answer is reconstructed.
/-- info: 'TraceTheorem.no_flag_in_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_flag_in_0

-- Trusting the solver shows up as `sorryAx`.
/-- warning: declaration uses `sorry` -/
#guard_msgs in
set_option veil.smt.trust true in
unsat trace [no_flag_in_0_trusted] {
  assert flag
} by veil_bmc

/--
info: 'TraceTheorem.no_flag_in_0_trusted' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_flag_in_0_trusted

/-! ## `sat trace … by` -/

-- The theorem states that the trace exists. Here it is proved by giving the trace by hand.
sat trace [flag_in_1] {
  set_flag
  assert flag
} by
  refine ⟨ActionTag_IndT, inferInstance, ActionTag_IndT.set_flag, {}, ⟨false⟩, ⟨true⟩, ?_⟩
  simp [nextSimp, invSimp]
  exact ⟨rfl, rfl⟩

/--
info: TraceTheorem.flag_in_1 :
  ∃ ActionTag __veil_tag _tr1_tag th st0 st1,
    (relationalTransitionSystem.assumptions th ∧ relationalTransitionSystem.init th st0) ∧
      (_tr1_tag = ActionTag_EnumClass.set_flag ∧ relationalTransitionSystem.tr th st0 (veil_term% Label.set_flag) st1) ∧
        (fun th st =>
            Theory.casesOn (readFrom th)
              (State.casesOn (getFrom st) fun flag_conc =>
                have flag := FieldRepresentation.get flag_conc;
                have χ := FieldAbstractType;
                flag = true))
          th st1
-/
#guard_msgs in
#check flag_in_1

/-- info: 'TraceTheorem.flag_in_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flag_in_1

/-! ## Named traces without a proof

Veil proves the theorem itself: `sat` by replaying the solver's trace, `unsat` with `veil.solver`. -/

#guard_msgs(drop warning, drop info) in
sat trace [flag_in_1_auto] {
  set_flag
  assert flag
}

/--
info: TraceTheorem.flag_in_1_auto :
  ∃ th st0 st1,
    (relationalTransitionSystem.assumptions th ∧ relationalTransitionSystem.init th st0) ∧
      relationalTransitionSystem.tr th st0 (veil_term% Label.set_flag) st1 ∧
        (fun th st =>
            Theory.casesOn (readFrom th)
              (State.casesOn (getFrom st) fun flag_conc =>
                let flag := FieldRepresentation.get flag_conc;
                let χ := FieldAbstractType;
                flag = true))
          th st1
-/
#guard_msgs in
#check flag_in_1_auto

/--
info: 'TraceTheorem.flag_in_1_auto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms flag_in_1_auto

#guard_msgs(drop warning, drop info) in
unsat trace [no_flag_in_0_auto] {
  assert flag
}

/--
info: TraceTheorem.no_flag_in_0_auto (th : Theory) (st0 : State FieldAbstractType) :
  ¬((relationalTransitionSystem.assumptions th ∧ relationalTransitionSystem.init th st0) ∧
      (fun th st =>
          Theory.casesOn (readFrom th)
            (State.casesOn (getFrom st) fun flag_conc =>
              let flag := FieldRepresentation.get flag_conc;
              let χ := FieldAbstractType;
              flag = true))
        th st0)
-/
#guard_msgs in
#check no_flag_in_0_auto

/--
info: 'TraceTheorem.no_flag_in_0_auto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_flag_in_0_auto

-- A fixed `any action` step is stated as `next`, without the tags of the query.
#guard_msgs(drop warning, drop info) in
sat trace [flag_after_any] {
  any action
  assert flag
}

/--
info: TraceTheorem.flag_after_any :
  ∃ th st0 st1,
    (relationalTransitionSystem.assumptions th ∧ relationalTransitionSystem.init th st0) ∧
      relationalTransitionSystem.next th st0 st1 ∧
        (fun th st =>
            Theory.casesOn (readFrom th)
              (State.casesOn (getFrom st) fun flag_conc =>
                let flag := FieldRepresentation.get flag_conc;
                let χ := FieldAbstractType;
                flag = true))
          th st1
-/
#guard_msgs in
#check flag_after_any

/--
info: 'TraceTheorem.flag_after_any' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms flag_after_any

end TraceTheorem
