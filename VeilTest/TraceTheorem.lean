module

public import Veil

/-!
Named trace commands with a proof (`sat trace [n] { … } by tac` and
`unsat trace [n] { … } by tac`) add a theorem `n`. These tests record the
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

-- A `sat trace` with no proof is still checked by the solver.
#guard_msgs(drop warning, drop info) in
sat trace [flag_in_1_auto] {
  set_flag
  assert flag
}

end TraceTheorem
