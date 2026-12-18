module

public import Veil

/-!
`sat trace [n] for th { … }` and `unsat trace [n] for th { … }` state a trace for one concrete
theory `th : M.Theory S…`: the sorts are fixed to `S…` and the theory to `th`, where a trace
without `for` quantifies over every sort and theory.

Here a visitor must reach `target`. When `slow` holds it must first `prepare`, so the shortest
trace has one step for a fast theory and two for a slow one; over every theory it has one.
-/

veil module TraceFor

type node

immutable individual target : node
immutable individual slow : Bool

relation visited (n : node) : Bool
individual ready : Bool

#gen_state

after_init {
  visited N := false
  ready := ¬ slow
}

action prepare {
  ready := true
}

action visit (n : node) {
  require ready
  visited n := true
}

#guard_msgs(drop warning) in
#gen_spec

def fastTh : Theory (Fin 2) := { target := 1, slow := false }
def slowTh : Theory (Fin 2) := { fastTh with slow := true }

/-! The shortest trace depends on the theory: `for slowTh` finds two steps, where the same trace
over every theory finds one. -/

/--
info: Found a trace with 2 steps in `any actions` for slowTh, and none shorter (slow_reach_minimal). Solver queries: 4, unsatisfiable: 1.
  Instantiation:
    node = Fin 2
  Theory:
    target = 1
    slow = true
  State 0 (via init):
    visited = {}
    ready = false
  State 1 (via prepare):
    visited = {}
    ready = true
  State 2 (via visit(n=1)):
    visited = {1}
    ready = true
Re-check with:
sat trace [slow_reach] for slowTh {
  prepare
  visit
  assert (visited target)
}
-/
#guard_msgs in
set_option veil.trace.maxSteps 4 in
sat trace [slow_reach] minimal for slowTh {
  any actions
  assert (visited target)
}

/--
info: Found a trace with 1 step in `any actions`, and none shorter (any_reach_minimal). Solver queries: 4, unsatisfiable: 1.
  Instantiation:
    node = Fin 1
  Theory:
    target = 0
    slow = false
  State 0 (via init):
    visited = {}
    ready = true
  State 1 (via visit(n=0)):
    visited = {0}
    ready = true
Re-check with:
sat trace [any_reach] {
  visit
  assert (visited target)
}
-/
#guard_msgs in
set_option veil.trace.maxSteps 4 in
sat trace [any_reach] minimal {
  any actions
  assert (visited target)
}

-- The theorems are stated over reachability, for the theory: no sort or theory is quantified, and
-- no unrolled step of the solver's query (tag, stutter) appears.
/--
info: TraceFor.slow_reach :
  ∃ st1,
    (relationalTransitionSystem (Fin 2)).reachableIn { target := Fin.ofNat 2 1, slow := true } 2 st1 ∧
      (fun th st =>
          Theory.casesOn (readFrom th) fun target slow =>
            State.casesOn (getFrom st) fun visited_conc ready_conc =>
              let visited := FieldRepresentation.get visited_conc;
              let ready := FieldRepresentation.get ready_conc;
              let χ := FieldAbstractType (Fin 2);
              visited target = true)
        { target := Fin.ofNat 2 1, slow := true } st1
-/
#guard_msgs in
#check slow_reach

/--
info: TraceFor.slow_reach_minimal (k : Nat) :
  k < 2 →
    ∀ (st1 : State (FieldAbstractType (Fin 2))),
      ¬((relationalTransitionSystem (Fin 2)).reachableIn { target := Fin.ofNat 2 1, slow := true } k st1 ∧
          (fun th st =>
              Theory.casesOn (readFrom th) fun target slow =>
                State.casesOn (getFrom st) fun visited_conc ready_conc =>
                  let visited := FieldRepresentation.get visited_conc;
                  let ready := FieldRepresentation.get ready_conc;
                  let χ := FieldAbstractType (Fin 2);
                  visited target = true)
            { target := Fin.ofNat 2 1, slow := true } st1)
-/
#guard_msgs in
#check slow_reach_minimal

/-! Other proofs use them as statements about `reachableIn`, without unfolding anything. -/

example : ∃ s, (relationalTransitionSystem (Fin 2)).reachableIn slowTh 2 s ∧
    s.visited slowTh.target = true := by
  obtain ⟨s, hr, hv⟩ := slow_reach
  exact ⟨s, hr, hv⟩

example : ∀ k < 2, ∀ s, (relationalTransitionSystem (Fin 2)).reachableIn slowTh k s →
    s.visited slowTh.target ≠ true :=
  fun k hk s hr hv => slow_reach_minimal k hk s ⟨hr, hv⟩

-- The existence theorem does not depend on the solver: it replays the trace.
/--
info: 'TraceFor.slow_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms slow_reach

/-! `unsat trace … for` proves that no trace reaches the assertion for that theory, and reports a
counterexample for a theory where one does. -/

/-- info: No trace with `any 1 or fewer actions` for slowTh (slow_needs_two). -/
#guard_msgs in
unsat trace [slow_needs_two] for slowTh {
  any 1 or fewer actions
  assert (visited target)
}

/--
error: Counterexample with 1 step in `any 1 or fewer actions` for fastTh, the shortest. Solver queries: 2, unsatisfiable: 1.
  Instantiation:
    node = Fin 2
  Theory:
    target = 1
    slow = false
  State 0 (via init):
    visited = {}
    ready = true
  State 1 (via visit(n=1)):
    visited = {1}
    ready = true
Re-check with:
sat trace for fastTh {
  visit
  assert (visited target)
}
-/
#guard_msgs in
unsat trace for fastTh {
  any 1 or fewer actions
  assert (visited target)
}

/-! A trace with fixed steps can be stated for a theory too. -/

/--
info: Found a trace for fastTh.
  Instantiation:
    node = Fin 2
  Theory:
    target = 1
    slow = false
  State 0 (via init):
    visited = {}
    ready = true
  State 1 (via visit(n=1)):
    visited = {1}
    ready = true
-/
#guard_msgs in
sat trace [fast_visit] for fastTh {
  visit
  assert (visited target)
}

/-- info: No trace for slowTh (slow_cannot_visit_first). -/
#guard_msgs in
unsat trace [slow_cannot_visit_first] for slowTh {
  visit
  assert (visited target)
}

/-! An enumeration works as a sort too (`Veil.Enumeration` shows the states' relations). -/

inductive Node | a | b
  deriving DecidableEq, Inhabited, Repr, Veil.Enumeration

def slowEnumTh : Theory Node := { target := .b, slow := true }

/--
info: Found a trace with 2 steps in `any actions` for slowEnumTh, and none shorter (slow_enum_reach_minimal). Solver queries: 4, unsatisfiable: 1.
  Instantiation:
    node = Node
  Theory:
    target = TraceFor.Node.b
    slow = true
  State 0 (via init):
    visited = {}
    ready = false
  State 1 (via prepare):
    visited = {}
    ready = true
  State 2 (via visit(n=TraceFor.Node.b)):
    visited = {TraceFor.Node.b}
    ready = true
Re-check with:
sat trace [slow_enum_reach] for slowEnumTh {
  prepare
  visit
  assert (visited target)
}
-/
#guard_msgs in
set_option veil.trace.maxSteps 4 in
sat trace [slow_enum_reach] minimal for slowEnumTh {
  any actions
  assert (visited target)
}

/--
info: No trace with `any 1 or fewer actions` for slowEnumTh (slow_enum_needs_two).
-/
#guard_msgs in
unsat trace [slow_enum_needs_two] for slowEnumTh {
  any 1 or fewer actions
  assert (visited target)
}

/-! Errors. -/

/-- error: a trace with `any actions`, `any n or fewer actions` or `for` proves its own theorems; remove the proof -/
#guard_msgs in
sat trace [with_proof] for fastTh {
  visit
  assert (visited target)
} by veil_trace_witness

/--
error: the theory of `for` must have type `TraceFor.Theory` applied to the module's 1 sorts, but it has type Nat
-/
#guard_msgs in
sat trace for (3 : Nat) {
  visit
  assert (visited target)
}

/-- error: `minimal` needs an `any actions` or `any n or fewer actions` line -/
#guard_msgs in
sat trace minimal for fastTh {
  visit
  assert (visited target)
}

end TraceFor

/-! A module with a value parameter: the trace statement would let the solver choose the parameter
rather than take the theory's, so `for` is refused. -/
veil module TraceForParam

param bound : Nat
individual count : Nat

after_init { count := 0 }

action step {
  require count < bound
  count := count + 1
}

#gen_spec

/-- error: `for` does not support a module with value parameters (`param`) yet -/
#guard_msgs in
sat trace for ({} : Theory 2) {
  step
  assert (count = 1)
}

end TraceForParam
