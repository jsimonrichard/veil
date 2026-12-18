module

public import Lean.Data.Options
import Lean.Util.Trace

public section
open Lean

/-! # Veil

Veil is a _foundational_ framework for (1) specifying, (2)
implementing, (3) testing, and (4) proving safety (and, in the future,
liveness) properties of state transition systems, with a focus on
distributed protocols.

Veil is embedded in the Lean 4 proof assistant and provides push-button
verification for transition systems and their properties expressed
decidable fragments of first-order logic, with the full power of a
modern higher-order proof assistant available when automation falls
short.

This file serves as the root of the `Veil` library. It provides
definitions, options, and attributes that are used throughout the
framework.
-/

/-! ## Trace classes -/

initialize
  registerTraceClass `veil (inherited := true)
  registerTraceClass `veil.info
  registerTraceClass `veil.warning
  registerTraceClass `veil.debug
  registerTraceClass `veil.desugar
  registerTraceClass `veil.wp
  registerTraceClass `veil.timing
  registerTraceClass `veil.extraction
  registerTraceClass `veil.trace.search
  -- Performance trace classes (integrate with Lean's profiler)
  registerTraceClass `veil.perf (inherited := true)
  registerTraceClass `veil.perf.elaborator
  registerTraceClass `veil.perf.tactic
  registerTraceClass `veil.perf.extract
  registerTraceClass `veil.perf.smt
  registerTraceClass `veil.perf.definition
  registerTraceClass `veil.perf.discharger

/-! ## Options -/

namespace Veil
/-- Veil does some pretty crazy stuff, so we override some of Lean's defaults
when you open a `veil module`. -/
def veilDefaultOptions : List (Name × DataValue) := [
  -- Helpful when elaborating nested procedures.
  (`maxRecDepth, DataValue.ofNat 1024),
  -- Needed because the model checker produces the code for the transition
  -- system (partly) via typeclass inference.
  (`maxHeartbeats, DataValue.ofNat 500000),
  (`synthInstance.maxSize, DataValue.ofNat 4096),
]

register_option veil.printCounterexamples : Bool := {
  defValue := true
  descr := "Print counterexamples (models) when they are found in `#check_invariants`."
}

register_option veil.unfoldGhostRel : Bool := {
  defValue := true
  descr := "If true, `veil_fol` will unfold ghost relations during \
  simplification. This is the behaviour in Veil 1.0. Otherwise, it \
  will use small-scale axiomatization. This option must be set before `#gen_spec`."
}

register_option veil.desugarTactic : Bool := {
  defValue := false
  descr := "If true, Veil-specific tactics will be desugared and the \
  desugared version will be displayed as a suggestion. \
  Note that the formatting of the desugared version depends on **whether \
  the original tactic is placed in isolation** (i.e., whether the lines \
  it spans contain only whitespace characters other than the tactic itself)."
}


register_option veil.violationIsError : Bool := {
  defValue := true
  descr := "If true, violations found by verification or model checking are \
  logged as errors. If false, they are logged as info messages."
}

register_option veil.warnHybridFields : Bool := {
  defValue := true
  descr := "Warn during state generation when a hybrid field's canonical fallback uses default \
    `Hashable` or `BEq` instances. Disable this if the field is known to stay in the concrete case."
}

register_option veil.extract.shareValueLets : Bool := {
  defValue := true
  descr := "If true (the default), extraction keeps ordinary value `let`s shared \
  in the extracted term instead of zeta-reducing them. Sharing makes the extracted \
  term smaller but costs extraction time, and the compiler's `pullInstances` and \
  `cse` passes run before its first `simp` and recover the sharing anyway. Join \
  points are shared either way; inlining those is exponential in the number of \
  sequential branches and no later pass can undo it."
}

inductive VeilSolver : Type where
  | smt
  | grind
  | grindAndSMT
  | custom

instance : Inhabited VeilSolver := ⟨.smt⟩

instance : ToString VeilSolver where
  toString
    | .smt => "smt"
    | .grind => "grind"
    | .grindAndSMT => "grindAndSMT"
    | .custom => "custom"

instance : Lean.KVMap.Value VeilSolver where
  toDataValue s := toString s
  ofDataValue?
    | .ofString "smt" => some .smt
    | .ofString "grind" => some .grind
    | .ofString "grind+smt" => some .grindAndSMT
    | .ofString "custom" => some .custom
    | _ => none

register_option veil.solver : VeilSolver := {
  defValue := .smt
  descr := "Solver strategy used by `veil_solve`.
   - `smt` uses `veil_smt`
   - `grind` uses Lean's `grind`
   - `grind+smt` tries `grind` first, then falls back to `veil_smt`
   - `custom` uses a user-provided `veil_solve` tactic

  For `custom`, define a macro such as
  ```lean
  macro_rules
  | `(tactic| veil_solve) => `(tactic| <your tactic here>)
  ```"
}

register_option veil.smt.finiteModelFind : Bool := {
  defValue := true
  descr := "If true, the SMT solver will use finite model finding mode (finite-model-find). \
  If you work in a decidable fragment, this will tend to speed things up."
}

register_option veil.smt.trust : Bool := {
  defValue := true
  descr := "If true, `veil_smt` trusts unsat results from the SMT solver. \
  If false, `veil_smt` asks the SMT backend to reconstruct Lean proofs."
}

register_option veil.smt.fmfBound : Bool := {
  defValue := false
  descr := "Whether cvc5 does finite model finding for bounded integer quantifiers (`fmf-bound`), \
  which lean-smt makes of `∀ x : Fin k`. Without it, a satisfiable query over a `Fin k` sort comes \
  back unknown. Trace queries for a concrete theory set it; elsewhere it can slow the solver down."
}

register_option veil.smt.stepTheorems : Bool := {
  defValue := false
  descr := "When `veil.smt.trust` is false, whether each step of the reconstructed proof becomes \
  a theorem, so that the kernel checks them one by one. Large proofs need far less memory, but the \
  proof is only valid in an environment with these theorems."
}

register_option veil.smt.timeout : Nat := {
  defValue := 60
  descr := "Timeout for the SMT solver in seconds. Default is 60 seconds."
}

register_option veil.trace.maxSteps : Nat := {
  defValue := 64
  descr := "The longest trace `sat trace { … any actions … }` searches for. The search fails \
  with an error if no trace of at most this many steps exists."
}

register_option veil.trace.initialSteps : Nat := {
  defValue := 8
  descr := "The bound `sat trace { … any actions … }` first searches up to; it is doubled until a \
  trace is found. Set it to a known length (e.g. from `#model_check`) to start there."
}

register_option veil.trace.shrink : String := {
  defValue := "binary"
  descr := "How `sat trace … minimal { … any actions … }` shortens the trace it found. \
  \"binary\" first asks for one step fewer, then halves the gap between what is known to exist \
  and what is known not to; \
  \"linear\" asks for one step fewer each time, which needs a single unsatisfiable query but \
  can take as many satisfiable ones as the trace has steps."
}

register_option veil.trace.findShortestCounterexample : Bool := {
  defValue := true
  descr := "Whether a failing `unsat trace` with `any actions` or `any n or fewer actions` reports \
  the shortest counterexample. Shortening it asks the solver a few more queries (as \
  `veil.trace.shrink` says), only once the claim has failed; they prove no theorem, so they \
  trust the solver whatever `veil.smt.trust` says."
}

register_option veil.trace.debug.failDecode : Bool := {
  defValue := false
  descr := "For tests: make reading a trace out of a satisfiable symbolic trace query's model \
  fail, as if the model could not be decoded."
}

register_option veil.experimental.wpCompact : Bool := {
  defValue := true
  descr := "Experimental. If true, compact generated `wp_local_eq.pred` definitions by sharing duplicated postcondition branches with `letEq` and exposing abstract-state conditionals field-wise."
}

register_option veil.temporal.moduleAtoms : Bool := {
  defValue := false
  descr := "Set by Veil while it elaborates a temporal formula of a module, not meant to be set by hand. \
  If true, the atoms of `[ltl| …]` and `[tlfml| …]` are read against the current module: `⌜ t ⌝` sees its \
  theory and state fields, as an assertion does, and `a` in `Enabled a`, `⟨ a ⟩`, `𝒲ℱ a` and `𝒮ℱ a` is one of \
  its actions, whose parameters left open (as `·`, or by leaving out the trailing arguments) stand for some value."
}

register_option veil.frame : Bool := {
  defValue := true
  descr := "Enable structural frame proofs for weakest-precondition invariant VCs."
}

register_option veil.deferVCGeneration : Bool := {
  defValue := false
  descr := "If true, procedures and actions declared while this option is set do not generate their verification definitions, \
  and `#gen_spec` run while it is set generates no verification conditions, so it also skips the assertion-failure (`doesNotThrow`) checks. \
  The first verification command (e.g. `#check_invariants`) generates the definitions and runs the checks. \
  If the option is turned off within a module, the next declaration or `#gen_spec` first generates the definitions deferred so far. \
  `#model_check`, `#simulate`, and `#temporal_check` need neither."
}

register_option veil.simulate.numTraces : Nat := {
  defValue := 10000
  descr := "Number of simulation traces to attempt, stopping early on a violation or cancellation. Default is 10000."
}

register_option veil.simulate.maxSteps : Nat := {
  defValue := 100
  descr := "Maximum number of action transitions per simulation trace, excluding the initial state. Default is 100."
}

register_option veil.modelChecker.maxStoredBuilds : Nat := {
  defValue := 1
  descr := "Maximum number of compiled builds of `#model_check`, `#simulate`, and `#temporal_check` stored in \
  `.lake/model_checker_builds`; 0 means no limit, so builds are never deleted. When a run ends, \
  cleanup keeps the most recently compiled builds up to this limit, allowing later runs to reuse \
  them. Builds that running checks use are never deleted, even beyond the limit. Cleanup is \
  skipped if another build holds the build lock. The default of 1 retains the latest build."
}

register_option veil.modelChecker.maxStoredCheckers : Nat := {
  defValue := 8
  descr := "Maximum number of model checker binaries built by `#mc_config` stored in \
  `.lake/model_checkers`; 0 means no limit. Each build deletes the least recently built ones \
  beyond this limit. Deleting a binary does not stop a process running it."
}

register_option veil.modelChecker.buildOnly : Bool := {
  defValue := false
  descr := "Build the binary of `#model_check`, `#simulate`, and `#temporal_check` inside a module without running it, \
  whatever mode the command names, and report it and the time of each phase of the build as an \
  info message whose last line is `VEIL_BUILD_ONLY` followed by a JSON object. As for \
  `#mc_config`, the binary is copied to `.lake/model_checkers` \
  (see `veil.modelChecker.maxStoredCheckers`), but the build runs synchronously. For scripts that \
  time the compiled checker outside the elaborator, such as `scripts/bench-model-check.py`; not \
  meant for the editor, where the synchronous build holds up the commands after it."
}

register_option veil.modelChecker.irOnly : Bool := {
  defValue := false
  descr := "Compile the entry point of `#model_check`, `#simulate`, and `#temporal_check` inside a module \
  as a compiled check does, whatever mode the command names, but neither emit C, build, nor run it. \
  Instead, write the compiler IR of the entry point and of the declarations of the current file \
  that it uses, the specializations made for it included, to \
  `.lake/model_checker_ir/<module>/<command>_<position>.ir`, and report it as an info message whose \
  last line is `VEIL_IR_ONLY` followed by a JSON object. Takes precedence over \
  `veil.modelChecker.buildOnly`."
}

end Veil
