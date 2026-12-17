module

public import Veil
public import Examples.Demo.TimingNI

/-! # Closing a timing side channel, and proving it closed

`TimingLeak.lean` models a reader core whose load retires later when another core (the owner)
holds the line modified, a secret of the owner (`victim`). Shortest traces show the leak (2 steps
against 4) and refute timing non-interference.

This file fixes the cache by making the slow path constant: a load always snoops the owner and
always waits for a write-back, whether or not the owner held the line modified. Then the load
retires after 4 steps for either value of the secret, and timing non-interference holds. It is
proved for every number of cores and every pair of theories that differ only in the secret, by a
lock-step simulation: two runs that take the same actions keep the same observable state.

- `sat trace … minimal` measures the latency for two concrete theories, as in `TimingLeak.lean`:
  4 steps for both.
- `timing_NI_holds` proves non-interference for all theories, with no solver: a relation `R` on
  the states of the two runs (everything but `modified` and `memValid` equal) holds initially and
  is kept by each step (`init_sim`, `step_sim`), and
  `RelationalTransitionSystem.reachableIn_simulate` carries it along any run.
-/

-- Reconstruct the solver's proofs instead of trusting them.
set_option veil.smt.trust false

veil module TimingFixed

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
-- The owner has written the line back for the pending load.
individual flushed : Bool

#gen_state

assumption reader ≠ owner

after_init {
  pending C := false
  retired C := false
  modified C := decide $ victim ∧ C = owner
  writingBack C := false
  memValid := ¬ victim
  flushed := false
}

-- The reader issues its load.
action issue (c : cpu) {
  require c = reader
  require ¬ pending c ∧ ¬ retired c
  pending c := true
}

-- The fix: a pending load always snoops the owner, which always writes the line back, whether or
-- not it held the line modified. In `TimingLeak.lean`, `snoop` requires `modified c`, the secret.
action snoop (c : cpu) {
  require pending reader
  require c = owner
  require ¬ writingBack c ∧ ¬ flushed
  modified c := false
  writingBack c := true
}

-- The write-back completes: memory is current again.
action writeBack (c : cpu) {
  require writingBack c
  writingBack c := false
  memValid := true
  flushed := true
}

-- Memory serves the load once the owner has written the line back (in `TimingLeak.lean`, as soon
-- as memory is valid, which depends on the secret).
action serve (c : cpu) {
  require pending c
  require flushed
  pending c := false
  retired c := true
}

-- A load is served from current memory.
invariant [flushed_mem_valid] flushed → memValid

#gen_spec

/-! ## The latency of the load, for each value of the secret -/

def cleanTh : Theory (Fin 2) := { reader := 1, owner := 0, victim := false }
def victimTh : Theory (Fin 2) := { cleanTh with victim := true }

/--
info: Found a trace with 4 steps in `any actions` for cleanTh, and none shorter (clean_retires_minimal). Solver queries: 2, unsatisfiable: 1.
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
    flushed = false
  State 1 (via issue(c=1)):
    pending = {1}
    retired = {}
    modified = {}
    writingBack = {}
    memValid = true
    flushed = false
  State 2 (via snoop(c=0)):
    pending = {1}
    retired = {}
    modified = {}
    writingBack = {0}
    memValid = true
    flushed = false
  State 3 (via writeBack(c=0)):
    pending = {1}
    retired = {}
    modified = {}
    writingBack = {}
    memValid = true
    flushed = true
  State 4 (via serve(c=1)):
    pending = {}
    retired = {1}
    modified = {}
    writingBack = {}
    memValid = true
    flushed = true
Re-check with:
sat trace [clean_retires] for cleanTh {
  issue
  snoop
  writeBack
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
    flushed = false
  State 1 (via issue(c=1)):
    pending = {1}
    retired = {}
    modified = {0}
    writingBack = {}
    memValid = false
    flushed = false
  State 2 (via snoop(c=0)):
    pending = {1}
    retired = {}
    modified = {}
    writingBack = {0}
    memValid = false
    flushed = false
  State 3 (via writeBack(c=0)):
    pending = {1}
    retired = {}
    modified = {}
    writingBack = {}
    memValid = true
    flushed = true
  State 4 (via serve(c=1)):
    pending = {}
    retired = {1}
    modified = {}
    writingBack = {}
    memValid = true
    flushed = true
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

/-! Both retire after 4 steps, and in no fewer (`clean_retires_minimal`,
`victim_retires_minimal`). That is one pair of theories; the rest of the file proves the same for
all of them. -/

/-! ## Timing non-interference, for every number of cores -/

variable {cpu : Type} [DecidableEq cpu] [Inhabited cpu]

/-- The module's transition system, for the cores `cpu`. -/
noncomputable abbrev sys := relationalTransitionSystem cpu
abbrev St := State (FieldAbstractType cpu)

/-- The theories agree on everything but the secret. -/
def lowTh (a b : Theory cpu) : Prop := a.reader = b.reader ∧ a.owner = b.owner
/-- The reader sees the same state: its loads, issued and retired. -/
def low (s t : St (cpu := cpu)) : Prop := s.pending = t.pending ∧ s.retired = t.retired
/-- The reader's load has retired. -/
def loadRetired (th : Theory cpu) (s : St (cpu := cpu)) : Prop := s.retired th.reader = true

/-- The two runs agree on everything but the traces of the secret, `modified` and `memValid`. -/
def R (s t : St (cpu := cpu)) : Prop :=
  s.pending = t.pending ∧ s.retired = t.retired ∧ s.writingBack = t.writingBack ∧
    s.flushed = t.flushed

/-- Each step of one run is matched by the same action in the other. No action's guard reads the
secret, so the same action is enabled in both, and it changes the fields of `R` alike. The matching
state is the first run's, with the other run's `modified` and `memValid` updated by the action. -/
theorem step_sim {th₁ th₂ : Theory cpu} (hlow : lowTh th₁ th₂) (s₁ s₂ s₁' : St (cpu := cpu))
    (hR : R s₁ s₂) (hn : (sys (cpu := cpu)).next th₁ s₁ s₁') :
    ∃ s₂', (sys (cpu := cpu)).next th₂ s₂ s₂' ∧ R s₁' s₂' := by
  obtain ⟨hr, ho⟩ := hlow
  obtain ⟨hp, hre, hw, hf⟩ := hR
  obtain ⟨l, hl⟩ := hn
  cases l with
  | issue c =>
    refine ⟨{ s₁' with modified := s₂.modified, memValid := s₂.memValid }, ⟨.issue c, ?_⟩,
      rfl, rfl, rfl, rfl⟩
    simp [nextSimp, invSimp, smtSimp, sys] at hl ⊢
    simp only [← hr, ← hp, ← hre, ← hw, ← hf]
    obtain ⟨h1, h2, h3, h4, h5, -, h7, -, h9⟩ := hl
    exact ⟨h1, h2, h3, h4, h5, h7, h9⟩
  | snoop c =>
    let s₂' : St (cpu := cpu) := { s₁' with
      modified := fun x => !decide (c = x) && s₂.modified x
      memValid := s₂.memValid }
    refine ⟨s₂', ⟨.snoop c, ?_⟩, rfl, rfl, rfl, rfl⟩
    simp [nextSimp, invSimp, smtSimp, sys, s₂'] at hl ⊢
    simp only [← hr, ← ho, ← hp, ← hre, ← hw, ← hf]
    obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, -, h10⟩ := hl
    exact ⟨h1, h2, h3, h4, h5, h6, h8, h10⟩
  | writeBack c =>
    refine ⟨{ s₁' with modified := s₂.modified, memValid := true }, ⟨.writeBack c, ?_⟩,
      rfl, rfl, rfl, rfl⟩
    simp [nextSimp, invSimp, smtSimp, sys] at hl ⊢
    simp only [← hp, ← hre, ← hw]
    obtain ⟨h1, h2, h3, -, h5, -, h7⟩ := hl
    exact ⟨h1, h2, h3, h5, h7⟩
  | serve c =>
    refine ⟨{ s₁' with modified := s₂.modified, memValid := s₂.memValid }, ⟨.serve c, ?_⟩,
      rfl, rfl, rfl, rfl⟩
    simp [nextSimp, invSimp, smtSimp, sys] at hl ⊢
    simp only [← hp, ← hre, ← hw, ← hf]
    obtain ⟨h1, h2, h3, h4, -, h6, -, h8⟩ := hl
    exact ⟨h1, h2, h3, h4, h6, h8⟩

/-- The other theory's assumptions hold, and its initial state agrees with the first's on `R`: the
secret only sets `modified` and `memValid`. -/
theorem init_sim {th₁ th₂ : Theory cpu} (hlow : lowTh th₁ th₂) (s₁ : St (cpu := cpu))
    (ha : (sys (cpu := cpu)).assumptions th₁) (hi : (sys (cpu := cpu)).init th₁ s₁) :
    (sys (cpu := cpu)).assumptions th₂ ∧ ∃ s₂, (sys (cpu := cpu)).init th₂ s₂ ∧ R s₁ s₂ := by
  obtain ⟨hr, ho⟩ := hlow
  simp [nextSimp, invSimp, smtSimp, instIsSubStateOfRefl.setIn_overwrite, sys] at ha hi ⊢
  let s₂ : St (cpu := cpu) := { s₁ with
    modified := fun x => th₂.victim && decide (x = th₂.owner)
    memValid := !th₂.victim }
  refine ⟨hr ▸ ho ▸ ha, s₂, ?_, ?_⟩
  · exact ⟨hi.1, hi.2.1, fun _ => rfl, hi.2.2.2.1, by simp [s₂], hi.2.2.2.2.2⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- Timing non-interference holds for the fixed cache: theories that differ only in the secret
retire the reader's load after the same least number of steps, for any number of cores. -/
theorem timing_NI_holds : Timing.timingNI (sys (cpu := cpu)) loadRetired lowTh low :=
  Timing.timingNI_of_simulation _ _ _ _ R
    (fun _ _ ⟨hr, ho⟩ => ⟨hr.symm, ho.symm⟩)
    (fun _ _ hlow => init_sim hlow)
    (fun _ _ hlow => step_sim hlow)
    (fun _ _ ⟨hr, _⟩ _ _ ⟨_, hre, _⟩ h => by
      simp only [loadRetired] at h ⊢
      rw [← hr, ← hre]
      exact h)

/-- info: 'TimingFixed.timing_NI_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms timing_NI_holds

end TimingFixed
