module

public import Veil
public import Examples.Demo.TimingNI

/-! # A timing side channel, measured by shortest traces

A reader core loads a cache line. If another core (the *owner*) holds the line
modified, the owner must first write it back to memory, so the load takes
longer to retire. Whether the owner holds the line modified is a secret of the
owner (`victim`), which the reader should not learn. It does: the shortest
execution that retires the load is longer when `victim` holds.

Veil finds and proves these lengths with `sat trace … minimal` and
`any actions`:

- `sat trace [t] minimal { … any actions … }` finds the length `n` of the
  shortest trace and adds two theorems, stated over the module's step-counted
  reachability `reachableIn`: `t` (a state reachable in `n` steps satisfies
  the assertions, checked by replaying the trace in the kernel) and
  `t_minimal` (no state reachable in fewer steps does).
- `unsat trace [t] { … any actions … }` proves that no state reachable in up to
  `veil.trace.maxSteps` steps satisfies the assertions.

A trace query is taken over every instantiation of the module: every number of
cores, every choice of `reader`, `owner` and `victim`. To measure the latency
of one configuration, the traces below are stated `for` a concrete theory: two
cores, and the secret off (`cleanTh`) or on (`victimTh`). The two theories
differ only in the secret.
-/

-- Reconstruct the solver's proofs instead of trusting them, so that no theorem
-- below depends on the solver.
set_option veil.smt.trust false

veil module TimingLeak

type cpu

-- The core that loads the line.
immutable individual reader : cpu
-- The core that may hold the line modified.
immutable individual owner : cpu
-- The secret: whether the owner holds the line modified.
immutable individual victim : Bool

-- The reader has issued its load, which has not retired yet.
relation pending (c : cpu) : Bool
-- The reader's load has retired.
relation retired (c : cpu) : Bool
-- The core holds the line modified: memory is stale.
relation modified (c : cpu) : Bool
-- The core is writing the line back to memory.
relation writingBack (c : cpu) : Bool
-- Memory holds the current value of the line.
individual memValid : Bool

#gen_state

assumption reader ≠ owner

after_init {
  pending C := false
  retired C := false
  modified C := decide $ victim ∧ C = owner
  writingBack C := false
  memValid := ¬ victim
}

-- The reader issues its load.
action issue (c : cpu) {
  require c = reader
  require ¬ pending c ∧ ¬ retired c
  pending c := true
}

-- A pending load snoops the owner, which starts writing the line back.
action snoop (c : cpu) {
  require pending reader
  require modified c
  modified c := false
  writingBack c := true
}

-- The write-back completes: memory is current again.
action writeBack (c : cpu) {
  require writingBack c
  writingBack c := false
  memValid := true
}

-- Memory serves the load, once no core holds the line modified.
action serve (c : cpu) {
  require pending c
  require memValid
  pending c := false
  retired c := true
}

invariant [mem_valid_unless_modified] memValid ∨ (∃ c, modified c ∨ writingBack c)

#gen_spec

/-! ## The latency of the load, for each value of the secret -/

def cleanTh : Theory (Fin 2) := { reader := 1, owner := 0, victim := false }
def victimTh : Theory (Fin 2) := { cleanTh with victim := true }

/--
info: Found a trace with 2 steps in `any actions` for cleanTh, and none shorter (clean_retires_minimal). Solver queries: 2, unsatisfiable: 1.
  Instantiation:
    cpu = Fin 2
  Theory:
    reader = 1
    owner = 0
    victim = false
  State 0 (via init):
    pending = {}
    retired = {}
    modified = {}
    writingBack = {}
    memValid = true
  State 1 (via issue(c=1)):
    pending = {1}
    retired = {}
    modified = {}
    writingBack = {}
    memValid = true
  State 2 (via serve(c=1)):
    pending = {}
    retired = {1}
    modified = {}
    writingBack = {}
    memValid = true
Re-check with:
sat trace [clean_retires] for cleanTh {
  issue
  serve
  assert (retired reader)
}
-/
#guard_msgs in
sat trace [clean_retires] minimal for cleanTh {
  any actions
  assert (retired reader)
}

/--
info: Found a trace with 4 steps in `any actions` for victimTh, and none shorter (victim_retires_minimal). Solver queries: 2, unsatisfiable: 1.
  Instantiation:
    cpu = Fin 2
  Theory:
    reader = 1
    owner = 0
    victim = true
  State 0 (via init):
    pending = {}
    retired = {}
    modified = {0}
    writingBack = {}
    memValid = false
  State 1 (via issue(c=1)):
    pending = {1}
    retired = {}
    modified = {0}
    writingBack = {}
    memValid = false
  State 2 (via snoop(c=0)):
    pending = {1}
    retired = {}
    modified = {}
    writingBack = {0}
    memValid = false
  State 3 (via writeBack(c=0)):
    pending = {1}
    retired = {}
    modified = {}
    writingBack = {}
    memValid = true
  State 4 (via serve(c=1)):
    pending = {}
    retired = {1}
    modified = {}
    writingBack = {}
    memValid = true
Re-check with:
sat trace [victim_retires] for victimTh {
  issue
  snoop
  writeBack
  serve
  assert (retired reader)
}
-/
#guard_msgs in
sat trace [victim_retires] minimal for victimTh {
  any actions
  assert (retired reader)
}

/-! `clean_retires` states that, for `cleanTh`, some execution retires the load in
2 steps, and `clean_retires_minimal` that none retires it in fewer. For
`victimTh`, `victim_retires` and `victim_retires_minimal` say the same of 4
steps. Together they are the leak: an observer who counts the steps to
retirement can tell the two apart. -/

/-! ## The leak as a failure of non-interference

Timing non-interference says that two theories which differ only in the secret,
and whose initial states the reader cannot tell apart, retire the load in the
same number of steps. The four theorems above refute it for `cleanTh` and
`victimTh`: they are stated over `reachableIn`, as the statement is, so they
are used as they are. -/

/-- The module's transition system, for two cores. -/
noncomputable abbrev sys := relationalTransitionSystem (Fin 2)
abbrev St := State (FieldAbstractType (Fin 2))

/-- The theories agree on everything but the secret. -/
def lowTh (a b : Theory (Fin 2)) : Prop := a.reader = b.reader ∧ a.owner = b.owner
/-- The reader sees the same state: its loads, issued and retired. -/
def low (s t : St) : Prop := s.pending = t.pending ∧ s.retired = t.retired
/-- The reader's load has retired. -/
def loadRetired (th : Theory (Fin 2)) (s : St) : Prop := s.retired th.reader = true
/-- Timing non-interference (`Timing.timingNI`, in `TimingNI.lean`): theories that differ only in
the secret, from initial states the reader cannot tell apart, retire the load after the same least
number of steps. -/
def timingNI : Prop := Timing.timingNI sys loadRetired lowTh low

/-- The reader cannot tell the initial states apart. -/
theorem initial_states_low_equivalent (s₁ s₂ : St)
    (h₁ : sys.init cleanTh s₁) (h₂ : sys.init victimTh s₂) : low s₁ s₂ := by
  simp [nextSimp, invSimp, smtSimp, instIsSubStateOfRefl.setIn_overwrite, sys, cleanTh,
    victimTh] at h₁ h₂
  have cpus : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  refine ⟨funext fun c => ?_, funext fun c => ?_⟩ <;> rcases cpus c with rfl | rfl <;> simp_all

/-- The latencies differ (2 < 4), so timing non-interference fails. -/
theorem timing_NI_fails : ¬ timingNI := fun h => by
  have := h cleanTh victimTh ⟨rfl, rfl⟩ initial_states_low_equivalent 2 4
    ⟨clean_retires, fun k hk ⟨s, hr, hret⟩ => clean_retires_minimal k hk s ⟨hr, hret⟩⟩
    ⟨victim_retires, fun k hk ⟨s, hr, hret⟩ => victim_retires_minimal k hk s ⟨hr, hret⟩⟩
  omega

/-! No theorem takes the solver's word: the existence theorems replay the
solver's trace in the kernel, and the minimality theorems are the solver's
unsatisfiability proofs, reconstructed (`veil.smt.trust false`, set above).

`TimingFixed.lean` fixes the cache so that the load always takes the slow path, and proves
`Timing.timingNI` for it, for every number of cores. -/

/--
info: 'TimingLeak.timing_NI_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms timing_NI_fails

/-! ## Bounded safety

The reader's load cannot retire while the line is still modified: no execution
of up to 6 steps reaches such a state. One query covers every length up to the
bound. -/

/-- info: No trace with at most 6 steps in `any actions` (no_stale_read). -/
#guard_msgs in
set_option veil.trace.maxSteps 6 in
unsat trace [no_stale_read] {
  any actions
  assert (retired reader ∧ ∃ c, modified c)
}

/-! A counterexample is reported, the shortest one (unless
`veil.trace.findShortestCounterexample` is false). Here the claim
that the load never retires at all is false, and the shortest execution that
refutes it has 2 steps. -/

/--
error: Counterexample with 2 steps in `any actions`, the shortest. Solver queries: 2, unsatisfiable: 1.
  Instantiation:
    cpu = Fin 2
  Theory:
    reader = 1
    owner = 0
    victim = false
  State 0 (via init):
    pending = {}
    retired = {}
    modified = {}
    writingBack = {}
    memValid = true
  State 1 (via issue(c=1)):
    pending = {1}
    retired = {}
    modified = {}
    writingBack = {}
    memValid = true
  State 2 (via serve(c=1)):
    pending = {}
    retired = {1}
    modified = {}
    writingBack = {}
    memValid = true
Re-check with:
sat trace {
  issue
  serve
  assert (retired reader)
}
-/
#guard_msgs in
set_option veil.trace.maxSteps 6 in
unsat trace {
  any actions
  assert (retired reader)
}

/-! ## Proving a fixed trace

With the steps written out, `veil_trace_witness` proves the trace exists by
replaying the one the solver finds. -/

sat trace [victim_retires_by_hand] {
  assert victim
  issue
  snoop
  writeBack
  serve
  assert (retired reader)
} by veil_trace_witness

end TimingLeak
