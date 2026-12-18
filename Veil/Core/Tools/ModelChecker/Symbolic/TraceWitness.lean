module

public meta import Lean
public meta import Smt
public meta import Veil.Frontend.DSL.Module.VCGen.Common
public meta import Veil.Frontend.DSL.Tactic
public meta import Veil.Core.UI.Verifier.TraceCounterexample

/-!
# Trace queries and trace witnesses

This file asks the solver a bounded trace query synchronously, and proves
`sat trace` theorems by replaying the trace the solver found.

## Main definitions

* `Veil.TraceQueryAnswer`: what a trace query answered.
* `Veil.runTraceQuery`: run `veil_bmc` on a statement `∀ …, ¬ conj` and read the
  answer: the proof when it is unsatisfiable, the trace when it is satisfiable.
* `veil_trace_witness`: prove a goal `∃ …, conj`, as stated by
  `sat trace [n] { … } by veil_trace_witness`, by asking the solver for a trace
  and giving it as the witness. The kernel checks the trace; the solver is not
  trusted.

## Implementation notes

* The binders of a trace statement are named by `elabTraceSpec`: the module's
  sorts and typeclass instances, `ActionTag` and its enum instance, the tag and
  arguments of each transition (`_tr{i}_…`), the theory `th` and the states
  `st{i}`. The witness is chosen by binder name, and `buildTraceFromModel` reads
  the model by the same names.
* The solver is asked from the main thread only: lean-smt returns its models
  through an environment extension that parallel elaboration (`Elab.async`)
  cannot write. Trace theorems are elaborated with `Elab.async false`.
* The solver's sorts are finite: each becomes `Fin k` (or a module enum type),
  and their typeclass instances are synthesized for it.
-/

public meta section

namespace Veil
open Lean Elab Meta Term Tactic

/-- For Veil's tests only: when set, reading a trace out of a satisfiable trace query's model fails,
as if the model could not be decoded. -/
initialize traceDecodeFailureForTesting : IO.Ref Bool ← IO.mkRef false

/-- What a bounded trace query answered. -/
inductive TraceQueryAnswer where
  /-- The statement `∀ …, ¬ conj` holds: no such trace exists. `proof` proves it. -/
  | unsat (proof : Expr)
  /-- A trace exists, as read from the solver's model. -/
  | sat (trace : VeilTrace)
  /-- The solver gave up, failed, or its trace could not be read. -/
  | failed (reason : MessageData)

/-- Run `veil_bmc` on `stmt`, a statement `∀ …, ¬ conj` over `numTransitions`
transitions as `elabTraceSpec` builds it, and read the solver's answer. The solver is SMT
whatever `veil.solver` says: the trace comes from its model. `concrete?` is the theory the
statement is stated for, if any (it gives the trace's sorts and theory). -/
def runTraceQuery (stmt : Expr) (numTransitions : Nat) (concrete? : Option ConcreteTheory := none) :
    TermElabM TraceQueryAnswer := do
  let mod ← getCurrentModule
  let ch ← Std.CloseableChannel.new
  let name ← mkFreshUserName `traceQuery
  -- `initAsyncState` points lean-smt's results at our channel; restore whoever had it before.
  let saved := Smt.asyncState.getState (← getEnv)
  try
    let _ ← Smt.initAsyncState name (some ch)
    let mv ← mkFreshExprMVar stmt
    let tacticError? ← try
        -- Without recovery: a failure must not be admitted with `sorry` and read as `unsat`.
        -- `fmf-bound` lets cvc5 find models over the `Fin k` sorts of a concrete theory.
        let setOpts := fun o =>
          veil.smt.fmfBound.set (veil.smt.stepTheorems.set (veil.solver.set o .smt) true) concrete?.isSome
        let goals ← withOptions setOpts <|
          Tactic.run mv.mvarId! <| Tactic.withoutRecover <|
          Tactic.evalTactic (← `(tactic| veil_bmc))
        pure <| if goals.isEmpty then none else some m!"`veil_bmc` left goals:{goals.map (m!"\n{·}")}"
      catch ex => pure (some ex.toMessageData)
    let outputs ← collectSmtOutputs ch name
    let (errors, sat, unknown, _) ← categorizeSmtOutputs outputs
    if let some ex := errors[0]? then
      return .failed m!"the solver failed: {ex.toMessageData}"
    if !sat.isEmpty then
      let some model := sat.findSome? id
        | return .failed m!"the solver found a trace, but returned no model"
      try
        if ← traceDecodeFailureForTesting.get then
          throwError "injected failure (traceDecodeFailureForTesting)"
        return .sat (← buildTraceFromModel model mod numTransitions concrete?)
      catch ex =>
        return .failed m!"the solver found a trace, but it could not be read from the model: \
          {ex.toMessageData}"
    if let some reason := unknown[0]? then
      return .failed m!"the solver returned unknown: {reason}"
    if let some err := tacticError? then
      return .failed err
    return .unsat (← instantiateMVars mv)
  finally
    modifyEnv (Smt.asyncState.modifyState · fun _ => saved)

/-- Prove `stmt` by `veil_bmc` with the solver `veil.solver` names. -/
def proveByBmc (stmt : Expr) : TermElabM Expr := do
  let mv ← mkFreshExprMVar stmt
  let goals ← Tactic.run mv.mvarId! <| Tactic.withoutRecover <|
    Tactic.evalTactic (← `(tactic| veil_bmc))
  unless goals.isEmpty do throwError "`veil_bmc` left goals:{goals.map (m!"\n{·}")}"
  instantiateMVars mv

/-- `∀ xs, ¬ body` for the goal `∃ xs, body`. -/
partial def negateExists (e : Expr) : MetaM Expr := do
  match e.consumeMData with
  | .app (.app (.const ``Exists _) α) p =>
    let .lam n _ _ _ := p | throwError "expected a binder in {p}"
    withLocalDeclD n α fun x => do
      mkForallFVars #[x] (← negateExists (p.beta #[x]))
  | _ => return mkNot e

/-- `∃ xs, body` for the statement `∀ xs, ¬ body`: the inverse of `negateExists`. -/
partial def existsOfForallNot (e : Expr) : MetaM Expr := do
  match e.consumeMData with
  | .forallE n d b bi =>
    withLocalDecl n bi d fun x => do
      let body ← existsOfForallNot (b.instantiate1 x)
      mkAppM ``Exists #[← mkLambdaFVars #[x] body]
  | e => match_expr e with
    | Not p => return p
    | _ => throwError "expected a statement `∀ …, ¬ …`, found {e}"

/-- The number of the state `st{i}`, if `n` names one. -/
private def stateIndex? (n : Name) : Option Nat := do
  let .str .anonymous s := n | none
  let rest ← (s.dropPrefix? "st").map (·.toString)
  rest.toNat?

/-- The action a step of the trace took, and the arguments it took it with. -/
def stepAction (mod : Module) (tr : VeilTrace) (trIdx : Nat) : MetaM (Name × Array Expr) := do
  let some label := tr.labelExprs[trIdx - 1]?
    | throwError "the trace has no step {trIdx}"
  let label ← instantiateMVars label
  let .const ctor _ := label.getAppFn
    | throwError "step {trIdx} of the trace is not an action: {label}"
  let .str _ actName := ctor
    | throwError "step {trIdx} of the trace is not an action: {label}"
  unless mod.actions.any (·.name == .mkSimple actName) do
    throwError "step {trIdx} of the trace is not an action: {label}"
  return (.mkSimple actName, label.getAppArgs.extract mod.sortParams.size)

/-- Some value of type `α`, for an argument of an action the step did not take. -/
private def someValue (α : Expr) : MetaM Expr := do
  if let some inst ← synthInstance? (← mkAppM ``Inhabited #[α]) then
    return ← mkAppOptM ``Inhabited.default #[α, inst]
  if let some inst ← synthInstance? (← mkAppM ``Nonempty #[α]) then
    return ← mkAppOptM ``Classical.ofNonempty #[α, inst]
  throwError "no value of type {α} to give for an unused action argument"

/-- Prove a closed decidable proposition by evaluation. -/
private def proveByDecide (p : Expr) : MetaM Expr := do
  let p ← Core.betaReduce p
  let mv ← mkFreshExprMVar p
  let remaining ← Term.TermElabM.run' <| Tactic.run mv.mvarId! <| Tactic.withoutRecover do
    evalTactic (← `(tactic| first | decide | with_unfolding_all decide))
  unless remaining.isEmpty do throwError "could not prove {p} by evaluation"
  instantiateMVars mv

/-- The model's values for the fields of the instance binder `inst`, which the solver sees as
`inst.field`. -/
private def instanceFieldValues (tr : VeilTrace) (inst : Name) : IO (Std.HashMap Name Expr) := do
  let mut vals := {}
  for (nameExpr, v) in tr.extraVals do
    if let some (.str p field) ← getExprName tr.ctx nameExpr then
      if p == inst then vals := vals.insert (.mkSimple field) v
  return vals

/-- The instance `inst : α` of a module typeclass (such as `TotalOrder node`) as the solver
interpreted it: its data fields from the model, its axioms proved by evaluation on the solver's
finite sorts. -/
private def instanceFromModel (tr : VeilTrace) (inst : Name) (α : Expr)
    (vals : Std.HashMap Name Expr) : MetaM Expr := do
  let env ← getEnv
  let .const cName us := α.getAppFn | throwError "{inst} : {α} is not an instance of a structure"
  let some _ := getStructureInfo? env cName
    | throwError "{inst} : {α} is not an instance of a structure"
  let ctor := getStructureCtor env cName
  let mut e := mkAppN (mkConst ctor.name us) α.getAppArgs
  for field in getStructureFields env cName do
    let .forallE _ fty _ _ ← whnf (← inferType e)
      | throwError "unexpected constructor type for {cName}"
    let v ← if ← isProp fty then
        try proveByDecide fty
        catch ex => throwError "the solver's {inst} does not satisfy {field}: {ex.toMessageData}"
      else match vals[field]? with
        | some v => adaptSmtExprType v fty tr.enumAdapts
        | none => throwError "the solver's model gives no value for {inst}.{field}"
    e := mkApp e v
  return e

/-- The witness for the binder `n : α` of a trace statement. -/
private def witnessFor (mod : Module) (tr : VeilTrace) (n : Name) (α : Expr) : MetaM Expr := do
  if let some idx := mod.sortParams.findIdx? (·.1.name == n) then
    return tr.sortArgs[idx]!
  if n == actionTagTypeName then
    return mkConst (mod.name ++ Name.toEnumConcreteTypeName actionTagTypeName)
  if (← isClass? α).isSome then
    -- An instance the solver interpreted (such as `instantiate tot : TotalOrder node`) is built from
    -- the model; any other (`DecidableEq node`, …) is synthesized for the solver's sorts.
    let vals ← instanceFieldValues tr n
    if !vals.isEmpty then return ← instanceFromModel tr n α vals
    let some inst ← synthInstance? α
      | throwError "no instance of {α} for the solver's interpretation of the sorts"
    return inst
  if n == `th then return tr.theoryExpr
  if let some i := stateIndex? n then
    let some st := tr.stateExprs[i]? | throwError "the trace has no state {i}"
    return st
  if let some trIdx := isTransitionTag n then
    let (act, _) ← stepAction mod tr trIdx
    return mkConst (mod.name ++ Name.toEnumConcreteTypeName actionTagTypeName ++ act)
  if let some (trIdx, act, argIdx, _) := isAnyActionParam n then
    let (taken, args) ← stepAction mod tr trIdx
    if taken == act then
      let some a := args[argIdx]? | throwError "step {trIdx} has no argument {argIdx}"
      return a
    return ← someValue α
  if let some (trIdx, argIdx, _) := isSpecificActionParam n then
    let (_, args) ← stepAction mod tr trIdx
    let some a := args[argIdx]? | throwError "step {trIdx} has no argument {argIdx}"
    return a
  throwError "unexpected binder {n} : {α} in a trace statement"

/-- Instantiate the existential goal `g` with the trace `tr`, binder by binder, and return the goal
for the remaining conjunction. -/
partial def instantiateTraceWitness (mod : Module) (tr : VeilTrace) (g : MVarId) : MetaM MVarId := do
  let ty ← instantiateMVars (← g.getType)
  match ty.consumeMData with
  | .app (.app (.const ``Exists us) α) p =>
    let .lam n _ _ _ := p | throwError "expected a binder in {p}"
    let v ← witnessFor mod tr n α
    unless ← isDefEq (← inferType v) α do
      throwError "the trace's value for {n} has type {← inferType v}, expected {α}"
    let body := p.beta #[v]
    let g' ← mkFreshExprSyntheticOpaqueMVar body
    g.assign (mkApp4 (mkConst ``Exists.intro us) α p v g')
    instantiateTraceWitness mod tr g'.mvarId!
  | _ => return g

/-- Prove a goal `∃ …, init ∧ steps ∧ assertions`, as `sat trace [n] { … } by …` states it, by
asking the solver for a trace and replaying it: the trace is the witness, and the conjunction is
closed by evaluation. The solver's word is not taken: the kernel checks the trace. -/
syntax (name := veilTraceWitness) "veil_trace_witness" : tactic

/-- The trace, for messages. -/
def VeilTrace.describe (tr : VeilTrace) : MessageData := Id.run do
  let mut msg := m!"theory: {tr.theoryExpr}"
  for h : i in [:tr.stateExprs.size] do
    if i > 0 then
      msg := msg ++ match tr.labelExprs[i - 1]? with
        | some label => m!"\nstep {i}: {label}"
        | none => m!"\nstep {i}: (the trace records no action)"
    msg := msg ++ m!"\nstate {i}: {tr.stateExprs[i]}"
  return msg

/-- Replay the trace `tr` as the proof of the goal `g`. -/
def replayTrace (mod : Module) (tr : VeilTrace) (g : MVarId) : TacticM Unit := do
  let g ← instantiateTraceWitness mod tr g
  try
    -- Without recovery: a failed step must fail the replay, not be admitted with `sorry`.
    let remaining ← Tactic.run g <| Tactic.withoutRecover do
      evalTactic (← `(tactic|
        (simp [$(mkIdent `nextSimp):ident, $(mkIdent `invSimp):ident, $(mkIdent `smtSimp):ident,
          $(mkIdent ``instIsSubStateOfRefl.setIn_overwrite):ident,
          $(mkIdent ``instIsSubStateOfRefl.getFrom_id):ident,
          $(mkIdent ``instIsSubReaderOfRefl.readFrom_id):ident]) <;>
        first | done | decide | with_unfolding_all decide))
    unless remaining.isEmpty do
      throwError "remaining goals:{remaining.map (m!"\n{·}")}"
  catch ex =>
    throwError "the solver's trace could not be replayed: {ex.toMessageData}\n\
      The trace:\n{tr.describe}"

@[tactic veilTraceWitness]
def elabVeilTraceWitness : Tactic := fun _ => withMainContext do
  let mod ← getCurrentModule
  -- lean-smt hands models back through a main-thread-only environment extension, which a proof
  -- elaborated in parallel (`Elab.async`) cannot use.
  if let some decl := (← getEnv).asyncPrefix? then
    throwError "veil_trace_witness cannot ask the solver while {decl} is elaborated in parallel; \
      use `set_option Elab.async false in` on the declaration"
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let stmt ← negateExists ty
  let numTransitions ← forallTelescope stmt fun xs _ => do
    let states ← xs.filterM fun x => return (stateIndex? (← x.fvarId!.getUserName)).isSome
    if states.isEmpty then throwError "expected a trace statement, with states st0 … stₙ: {ty}"
    return states.size - 1
  -- The model is all we need, so the solver is trusted here: nothing it says is used unchecked.
  let answer ← withOptions (veil.smt.trust.set · true) <|
    runTraceQuery stmt numTransitions
  match answer with
  | .sat tr => replayTrace mod tr g; replaceMainGoal []
  | .unsat _ => throwError "no such trace exists"
  | .failed reason => throwError reason

end Veil
