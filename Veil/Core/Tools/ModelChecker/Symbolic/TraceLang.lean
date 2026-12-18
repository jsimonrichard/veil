module

public meta import Veil.Frontend.DSL.Infra.TraceSyntax
public meta import Lean
public meta import Lean.Parser
public meta import Veil.Util.Meta
public meta import Veil.Frontend.DSL.Module.Util.Assertions
public meta import Veil.Frontend.DSL.Module.Names
public meta import Veil.Frontend.DSL.Util
public meta import Veil.Core.Tools.ModelChecker.TransitionSystem
public meta import Veil.Core.Tools.Verifier.Server
public meta import Veil.Core.Tools.Verifier.Results
public meta import Veil.Frontend.DSL.Module.VCGen
public meta import Veil.Core.UI.Trace.TraceDisplay
public meta import Veil.Frontend.DSL.Infra.EnvExtensions
public meta import ProofWidgets.Component.HtmlDisplay
public meta import Veil.Core.UI.Widget.RefreshComponent
public meta import Veil.Frontend.DSL.Module.Elaborators.Verification
public meta import Veil.Util.StreamingInfo
public meta import Veil.Core.Tools.ModelChecker.Symbolic.TraceWitness

public meta section

/-!
  # Symbolic Trace Language

  This file defines the syntax and elaboration for symbolic model checking
  queries like `sat trace` and `unsat trace`.

  ## Example usage:

  ```lean4
  -- Automatic: registers with VCManager and runs SMT
  sat trace [can_elect_leader] {
    any 3 actions
    send
    assert (∃ l, leader l)
  }

  unsat trace {
    any 6 actions
    assert ¬ (leader L → le N L)
  }

  -- Manual: generates a theorem.
  -- `unsat`: `∀ …, ¬ (init ∧ steps ∧ assertions)`, e.g. by `veil_bmc`.
  unsat trace [no_early_leader] {
    any 2 actions
    assert (∃ l, leader l)
  } by veil_bmc

  -- `sat`: `∃ …, init ∧ steps ∧ assertions`, proved by giving the trace.
  sat trace [debug_trace] {
    send
    recv
  } by exact ⟨…⟩
  ```
-/

namespace Veil
open Lean Elab Command Term Meta ProofWidgets RefreshComponent

/-- A single line in a trace specification -/
inductive TraceSpecLine
  | action : Name → TraceSpecLine
  | anyAction : TraceSpecLine
  | anyNActions : Nat → TraceSpecLine
  /-- `any actions`: at most `veil.trace.maxSteps` steps, as many as the solver picks. -/
  | anyActions : TraceSpecLine
  /-- `any n or fewer actions`: at most `n` steps, as many as the solver picks. -/
  | anyNOrFewerActions : Nat → TraceSpecLine
  /-- One slot of segment `segment` (see `segmentCaps`) unrolled: a step by any action, or a
  stutter that keeps the state. -/
  | anyActionOrStutter (segment : Nat) : TraceSpecLine
  | assertion : Term → TraceSpecLine
deriving Inhabited, Repr

instance : ToString TraceSpecLine := ⟨fun
  | TraceSpecLine.action n => s!"action {n}"
  | TraceSpecLine.anyAction => "any action"
  | TraceSpecLine.anyNActions n => s!"any {n} actions"
  | TraceSpecLine.anyActions => "any actions"
  | TraceSpecLine.anyNOrFewerActions n => s!"any {n} or fewer actions"
  | TraceSpecLine.anyActionOrStutter j => s!"any action or stutter (segment {j})"
  | TraceSpecLine.assertion t => s!"assertion {t}"⟩

abbrev TraceSpec := List TraceSpecLine

def parseTraceSpec [Monad m] [MonadError m] (stx : Syntax) : m TraceSpec := do
  match stx with
  | `(traceSpec| $[$ts]* ) => do
    let ts ← ts.mapM fun t => match t with
      | `(traceLine| any action) | `(traceLine| * ) => return TraceSpecLine.anyAction
      | `(traceLine| any actions) => return TraceSpecLine.anyActions
      | `(traceLine| any $n:num or fewer actions) => do
        if n.getNat < 1 then throwErrorAt stx "any {n} or fewer actions: n must be >= 1"
        return TraceSpecLine.anyNOrFewerActions n.getNat
      | `(traceLine| any $n:num actions) => do
        if n.getNat < 2 then throwErrorAt stx "any {n} actions: n must be >= 2"
        return TraceSpecLine.anyNActions n.getNat
      | `(traceLine| assert $term) => return TraceSpecLine.assertion term
      | `(traceLine| $id:ident) => return TraceSpecLine.action id.raw.getId
      | _ => throwErrorAt stx "unsupported syntax"
    return ts.toList
  | _ => throwUnsupportedSyntax

open Lean.Parser.Term in
/-- Convert a bracketed binder to an explicit binder for use in existential quantification -/
private def toExplicitBindersForExists (stx : TSyntax `Lean.Parser.Term.bracketedBinder)
    : TermElabM (TSyntax `Lean.bracketedExplicitBinders) := do
  match stx with
  | `(bracketedBinder| ($id:ident : $tp)) | `(bracketedBinder| {$id:ident : $tp})
  | `(bracketedBinder| [$id:ident : $tp]) =>
    `(bracketedExplicitBinders| ($(identToBinderIdent id) : $tp))
  | `(bracketedBinder| [$tp]) =>
    let freshId := mkIdent (← mkFreshUserName `inst)
    `(bracketedExplicitBinders| ($(identToBinderIdent freshId) : $tp))
  | _ => throwError s!"toExplicitBindersForExists: unexpected syntax: {stx}"

/-- A pair of bracketed and explicit binders that are always created together -/
abbrev BinderPair := TSyntax `Lean.Parser.Term.bracketedBinder × TSyntax `Lean.bracketedExplicitBinders

/-- Accumulated binders during trace spec elaboration -/
structure BinderAccum where
  params : Array BinderPair := #[]
  tags : Array BinderPair := #[]

instance : Append BinderAccum where
  append a b := { params := a.params ++ b.params, tags := a.tags ++ b.tags }

def BinderAccum.all (acc : BinderAccum) : Array BinderPair := acc.tags ++ acc.params

/-- Create both bracketed and explicit binders for an identifier with type -/
private def mkBinderPair (id : Ident) (ty : Term) : TermElabM BinderPair := do
  return (← `(bracketedBinder| ($id : $ty)),
          ← `(bracketedExplicitBinders| ($(identToBinderIdent id) : $ty)))

/-- Create a tag binder for a transition -/
private def mkTagBinder (trIdx : Nat) : TermElabM (Ident × BinderPair) := do
  let tagId := mkIdent $ Name.mkSimple s!"_tr{trIdx}_tag"
  return (tagId, ← mkBinderPair tagId actionTagType)

/-- Create parameter binders with unique names for a transition -/
private def mkParamBinders (params : Array Parameter) (prefix_ : String)
    : TermElabM (Array Ident × Array BinderPair) := do
  let results ← params.mapIdxM fun idx p => do
    let uniqueId := mkIdent $ Name.mkSimple s!"{prefix_}_arg{idx}_{p.name}"
    return (uniqueId, ← mkBinderPair uniqueId p.type)
  return (results.map (·.1), results.map (·.2))

/-- Build the transition expression: `tag = tagMember ∧ rts.tr th st label st'` -/
private def mkTransitionExpr (rtsExpr theoryId currState nextState : TSyntax `term)
    (tagId : Ident) (actionName : Name) (argIdents : Array Ident) : TermElabM (TSyntax `term) := do
  let actionTagMember := mkIdent $ actionTagEnumInstName ++ actionName
  let labelConstructor := mkIdent $ labelTypeName ++ actionName
  let labelExpr ← `(term| ($labelConstructor $argIdents*))
  let trExpr ← `(term| (($rtsExpr).$(mkIdent `tr) $theoryId $currState $labelExpr $nextState))
  `(term| ($tagId = $actionTagMember ∧ $trExpr))

/-- Build a disjunction representing any action transition with ActionTag constraint -/
private def mkAnyActionDisjunction (mod : Module) (rtsExpr theoryId currState nextState : TSyntax `term)
    (tagId : Ident) (trIdx : Nat) : TermElabM (TSyntax `term × Array BinderPair) := do
  let results ← mod.actions.mapM fun act => do
    let (_, specificParams) ← mod.declarationAllParams act.name act.declarationKind
    let (argIdents, binders) ← mkParamBinders specificParams s!"_tr{trIdx}_act_{act.name}"
    return (← mkTransitionExpr rtsExpr theoryId currState nextState tagId act.name argIdents, binders)
  return (← repeatedOr (results.map (·.1)), results.flatMap (·.2))

/-- Collect module-level binders (sorts, user parameters, sort assumptions, user-defined typeclasses) -/
private def collectModuleBinders (mod : Module) : TermElabM (Array BinderPair) := do
  let sortBinders ← mod.uninterpretedParamBinders
  let typeclassParams := mod.parameters.filter fun p =>
    match p.kind with
    | .moduleTypeclass .sortAssumption | .moduleTypeclass .userDefined => true
    | _ => false
  let typeclassBinders ← typeclassParams.mapM (·.binder)
  let allBinders := sortBinders ++ typeclassBinders
  allBinders.mapM fun b => do return (b, ← toExplicitBindersForExists b)

/-- Create ActionTag type and enum binders -/
private def mkActionTagBinders : TermElabM (Array BinderPair) := do
  let typePair ← mkBinderPair actionTagType (← `(term| Type))
  let actionTagEnumClass := Ident.toEnumClass actionTagType
  let enumBinder ← `(bracketedBinder| ($actionTagEnumInst : $actionTagEnumClass $actionTagType))
  let enumExplicit ← `(bracketedExplicitBinders| ($(identToBinderIdent actionTagEnumInst) : $actionTagEnumClass $actionTagType))
  return #[typePair, (enumBinder, enumExplicit)]

/-- State threaded through trace spec elaboration -/
structure TraceElabState where
  /-- Remaining state identifiers (head is current state) -/
  states : List Ident
  /-- Transition counter for unique naming -/
  trIdx : Nat := 1
  /-- Accumulated assertions -/
  assertions : Array (TSyntax `term) := #[]
  /-- Accumulated binders -/
  binders : BinderAccum := {}
  /-- The segment and stutter flag of the previous slot, when it was a slot of a segment. -/
  prevStutter : Option (Nat × Ident) := none
  /-- The stutter flags of the slots so far. -/
  stutters : Array Ident := #[]

/-- Get current and next state, returning updated state list -/
def TraceElabState.advance (s : TraceElabState) : Option (Ident × Ident × TraceElabState) :=
  match s.states with
  | curr :: next :: rest => some (curr, next, { s with states := next :: rest, trIdx := s.trIdx + 1 })
  | _ => none

/-- Context for trace elaboration (immutable during processing) -/
structure TraceElabCtx where
  mod : Module
  rtsExpr : TSyntax `term
  theoryId : TSyntax `term
  theoryT : TSyntax `term
  stateT : TSyntax `term
  sorts : Array Ident

/-- The flag `_tr{trIdx}_stutter`: whether slot `trIdx` of an `any actions` segment is a stutter. -/
def stutterIdent (trIdx : Nat) : Ident := mkIdent <| Name.mkSimple s!"_tr{trIdx}_stutter"

/-- Process a transition (specific or any action), returning assertion and binders -/
private def processTransition (ctx : TraceElabCtx) (curr next : Ident) (trIdx : Nat)
    : TraceSpecLine → TermElabM (TSyntax `term × BinderAccum)
  | .action actionName => do
    let proc := ctx.mod.actions.find? (·.name == actionName)
    let specificParams ← match proc with
      | some p => pure (← ctx.mod.declarationAllParams p.name p.declarationKind).2
      | none => throwError s!"action '{actionName}' not found. Available: {ctx.mod.actions.map (·.name)}"
    let (tagId, tagPair) ← mkTagBinder trIdx
    let (argIdents, paramPairs) ← mkParamBinders specificParams s!"_tr{trIdx}"
    return (← mkTransitionExpr ctx.rtsExpr ctx.theoryId curr next tagId actionName argIdents,
            { params := paramPairs, tags := #[tagPair] })
  | .anyAction => do
    let (tagId, tagPair) ← mkTagBinder trIdx
    let (disjunction, paramBinders) ← mkAnyActionDisjunction ctx.mod ctx.rtsExpr ctx.theoryId curr next tagId trIdx
    return (disjunction, { params := paramBinders, tags := #[tagPair] })
  | .anyActionOrStutter _ => do
    let (tagId, tagPair) ← mkTagBinder trIdx
    let (disjunction, paramBinders) ← mkAnyActionDisjunction ctx.mod ctx.rtsExpr ctx.theoryId curr next tagId trIdx
    let stutterId := stutterIdent trIdx
    let stutterPair ← mkBinderPair stutterId (← `(term| Bool))
    return (← `(term| ($stutterId = true ∧ $next = $curr) ∨ ($stutterId = false ∧ $disjunction)),
            { params := paramBinders.push stutterPair, tags := #[tagPair] })
  | _ => unreachable!

/-- Process a user assertion (no state transition) -/
private def processAssertion (ctx : TraceElabCtx) (currState : Ident) (t : Term) : TermElabM (TSyntax `term) := do
  let fieldRepInstance ← `(term| $instAbstractFieldRepresentation $(ctx.sorts)*)
  let stateSortTerm ← `(term| $fieldAbstractDispatcher $(ctx.sorts)*)
  let wrappedTerm ← withTheoryAndStateFn ctx.mod (← `(uqc% (($t:term):Prop))) (some $ ← `(term|Prop)) ctx.theoryT ctx.stateT fieldRepInstance stateSortTerm
  `(term|($wrappedTerm $(ctx.theoryId) $currState))

/-- Expand anyNActions into individual anyAction entries -/
private def expandTraceLine : TraceSpecLine → List TraceSpecLine
  | .anyNActions k => List.replicate k .anyAction
  | other => [other]

/-- Process a single trace spec line, returning updated state -/
private def processLine (ctx : TraceElabCtx) (s : TraceElabState) : TraceSpecLine → TermElabM TraceElabState
  | .assertion t => do
    let curr := s.states.head!
    let assertion ← processAssertion ctx curr t
    return { s with assertions := s.assertions.push assertion }
  | line => do  -- .action, .anyAction or .anyActionOrStutter
    let (curr, next, s') ← s.advance.getDM (throwError "insufficient states for transition")
    let (assertion, newBinders) ← processTransition ctx curr next s.trIdx line
    let mut assertions := s'.assertions.push assertion
    let mut prevStutter := none
    let mut stutters := s'.stutters
    if let .anyActionOrStutter seg := line then
      let stutter := stutterIdent s.trIdx
      -- Stutters come last in each segment, so the steps of a segment are its first slots.
      if let some (prevSeg, prev) := s.prevStutter then
        if prevSeg == seg then
          assertions := assertions.push (← `(term| $prev = true → $stutter = true))
      prevStutter := some (seg, stutter)
      stutters := stutters.push stutter
    return { s' with assertions, binders := s'.binders ++ newBinders, prevStutter, stutters }

/-- Extract structured JSON trace from a discharger result (if SAT). -/
private def extractTraceJson? (result : Option (DischargerResult SmtResult)) : Option Json :=
  match result with
  | some (.proven _ (some (.sat counterexamples)) _)
  | some (.disproven (some (.sat counterexamples)) _) =>
    counterexamples.findSome? fun ce? => ce?.map (·.structuredJson)
  | _ => none

/-- Extract structured JSON trace and raw HTML from a discharger result (if SAT). -/
private def extractTraceData? (result : Option (DischargerResult SmtResult)) : Option (Json × Option ProofWidgets.Html) :=
  match result with
  | some (.proven _ (some (.sat counterexamples)) _)
  | some (.disproven (some (.sat counterexamples)) _) =>
    counterexamples.findSome? fun ce? => ce?.map (fun ce => (ce.structuredJson, some ce.rawHtml))
  | _ => none

/-- Log all errors from discharger results. -/
private def logDischargerErrors (dischargers : Array (DischargerResultData SmtResult)) : CommandElabM Unit := do
  for d in dischargers do
    if let some (.error exs _) := d.result then
      for (ex, _) in exs do logError ex.toMessageData

/-- Extract trace JSON from a VCResult's discharger results. -/
private def extractTraceJsonFromVC (vcResult : VCResult VCMetadata SmtResult) : Option Json :=
  vcResult.timing.dischargers.findSome? (extractTraceJson? ·.result)

/-- Extract trace JSON and raw HTML from a VCResult's discharger results. -/
private def extractTraceDataFromVC (vcResult : VCResult VCMetadata SmtResult) : Option (Json × Option ProofWidgets.Html) :=
  vcResult.timing.dischargers.findSome? (extractTraceData? ·.result)

/-- Check if we expect a trace based on query type and result. -/
private def shouldHaveTrace (isExpectedSat : Bool) (status : Option VCStatus) : Bool :=
  (isExpectedSat && status == some .proven) || (!isExpectedSat && status == some .disproven)

/-- Format a trace result status as a simple message (for widget display without trace JSON). -/
private def formatTraceStatus (isExpectedSat : Bool) (status : Option VCStatus) : String :=
  match status with
  | some .proven => if isExpectedSat then "Found satisfying trace" else "No counterexample found (as expected)"
  | some .disproven => if isExpectedSat then "No satisfying trace exists" else "Counterexample found"
  | some .unknown => "Solver returned unknown"
  | some .error => "Verification error"
  | some .timeout => "Solver timed out"
  | none => "Verification did not complete"

private def traceLoadingMessage : String := "⏳ Verifying trace query..."

private partial def runTraceRefreshStep (owner : VCManagerEnvironment) (getManager : BaseIO (VCManager VCMetadata SmtResult)) (managerId : ManagerId) (isExpectedSat : Bool) (_vcName : Name)
    (vcFilter : VCMetadata → Bool) (token : RefreshToken) : CoreM Unit := do
  -- CAREFUL: do not sleep while holding the lock
  IO.sleep 100
  let mgr ← getManager
  if (← owner.cancelTk.isSet) || mgr._managerId != managerId then
    throwError "verification interrupted: specification owner was canceled or reset"
  let result? ←
    if mgr.isDoneFiltered vcFilter then
      pure ((← mgr.toResults vcFilter).vcs.find? (vcFilter ·.metadata))
    else
      pure none
  match result? with
  | none =>
    token.update (.text traceLoadingMessage)
    runTraceRefreshStep owner getManager managerId isExpectedSat _vcName vcFilter token
  | some vcResult =>
    -- Show trace widget if we have JSON, otherwise show status message
    if let some (traceJson, rawHtml?) := extractTraceDataFromVC vcResult then
      let props : TraceDisplayProps :=
        { result := traceJson, layout := "vertical", rawHtml := rawHtml?,
          kind := .symbolicTrace }
      token.update (ProofWidgets.Html.ofComponent TraceDisplayViewer props #[])
    else
      token.update (.text s!"{formatTraceStatus isExpectedSat vcResult.status}")

/-- Display a streaming widget for trace verification that shows the TraceDisplayViewer when done. -/
private def displayTraceStreamingResults (stx : Syntax) (managerId : ManagerId) (isExpectedSat : Bool)
    (vcName : Name) (vcFilter : VCMetadata → Bool) : CommandElabM Unit := do
  let owner ← Verifier.getVCManagerOwner
  let getManager ← Verifier.captureVCManager
  let html ← Veil.keyedPerElaboration (← liftCoreM <| mkRefreshComponentM (.text traceLoadingMessage)
    (runTraceRefreshStep owner getManager managerId isExpectedSat vcName vcFilter))
  liftCoreM <| Widget.savePanelWidgetInfo
    (hash HtmlDisplayPanel.javascript)
    (return json% { html: $(← Server.rpcEncode html) })
    stx

/-- Log trace verification results (called asynchronously). -/
private def logTraceResults (stx : Syntax) (isExpectedSat : Bool) (vcName : Name)
    (vcFilter : VCMetadata → Bool) (results : VerificationResults VCMetadata SmtResult) : CommandElabM Unit := do
  let some vcResult := results.vcs.find? (vcFilter ·.metadata)
    | throwErrorAt stx s!"trace [{vcName}]: VC result not found"

  let traceJson? := extractTraceJsonFromVC vcResult
  let violationIsError := veil.violationIsError.get (← getOptions)
  let logViolation := if violationIsError then logErrorAt stx else logInfoAt stx

  match vcResult.status with
  | some .proven =>
    if isExpectedSat then
      if let some traceJson := traceJson? then logInfoAt stx m!"{Veil.TraceDisplay.formatResult .symbolicTrace traceJson}"
      else logInfoAt stx "Found satisfying trace"
  | some .disproven =>
    if isExpectedSat then logViolation "No satisfying trace exists"
    else if let some traceJson := traceJson? then
      logViolation m!"Counterexample found\n{Veil.TraceDisplay.formatResult .symbolicTrace traceJson}"
    else logViolation "Counterexample found"
  | some .unknown => logViolation "Solver returned unknown"
  | some .error => logViolation "Verification error"; logDischargerErrors vcResult.timing.dischargers
  | some .timeout => logViolation "Solver timed out"; logDischargerErrors vcResult.timing.dischargers
  | none => logViolation "Verification did not complete"

  if shouldHaveTrace isExpectedSat vcResult.status && traceJson?.isNone then
    logViolation "Could not extract trace JSON"; logDischargerErrors vcResult.timing.dischargers

/-! ## Segments

A *segment* is an `any actions` or `any n or fewer actions` line: a number of steps, each by any
action, that the solver picks, up to the segment's *cap* (`n`, or `veil.trace.maxSteps` for
`any actions`). Segments are numbered from 0 in the order of their lines. -/

/-- Whether `line` is a segment. -/
def TraceSpecLine.isSegment : TraceSpecLine → Bool
  | .anyActions | .anyNOrFewerActions _ => true
  | _ => false

/-- The cap of each segment of `spec`. -/
def segmentCaps (spec : TraceSpec) (maxSteps : Nat) : Array Nat :=
  spec.toArray.filterMap fun
    | .anyActions => some maxSteps
    | .anyNOrFewerActions n => some n
    | _ => none

/-- The segments of `spec`, as written: "`any actions`", or "its `any` lines" when there are
several. -/
def segmentsDesc (spec : TraceSpec) : String :=
  match spec.filter (·.isSegment) with
  | [.anyActions] => "`any actions`"
  | [.anyNOrFewerActions n] => s!"`any {n} or fewer actions`"
  | _ => "its `any` lines"

/-- The bound each segment of `spec` puts on the trace, in order. -/
def boundsDesc (spec : TraceSpec) (maxSteps : Nat) : String :=
  ", then ".intercalate <| spec.filterMap fun
    | .anyActions => some s!"at most {maxSteps} steps in `any actions`"
    | .anyNOrFewerActions n => some s!"`any {n} or fewer actions`"
    | _ => none

/-- Unroll segment `j` of `spec` to `slots[j]` slots: with `stutter`, each a step by any action or a
stutter, and otherwise a step by any action. The other lines are expanded as usual. -/
def unrollTraceSpec (spec : TraceSpec) (slots : Array Nat) (stutter : Bool) : TraceSpec := Id.run do
  let mut out : Array TraceSpecLine := #[]
  let mut j := 0
  for line in spec do
    if line.isSegment then
      let slot := if stutter then .anyActionOrStutter j else .anyAction
      out := out ++ Array.replicate slots[j]! slot
      j := j + 1
    else
      out := out ++ (expandTraceLine line).toArray
  return out.toList

/-- The first slot of each segment of `spec` unrolled to `slots`. -/
def segmentStarts (spec : TraceSpec) (slots : Array Nat) : Array Nat := Id.run do
  let mut starts := #[]
  let mut next := 1
  for line in spec do
    if line.isSegment then
      starts := starts.push next
      next := next + slots[starts.size - 1]!
    else if !(line matches .assertion _) then
      next := next + (expandTraceLine line).length
  return starts

/-- The statement of a trace query over an expanded spec, with its number of transitions:
`∃ …, conj` when `existential`, and otherwise `∀ …, ¬ conj`, the statement the solver refutes.
With `maxSteps?`, the slots of the segments take at most that many steps in all. -/
def mkTraceStatement (mod : Module) (expandedSpec : TraceSpec) (existential : Bool)
    (maxSteps? : Option Nat := none) : TermElabM (Term × Nat) := do
  let numTransitions := expandedSpec.filter (!· matches .assertion _) |>.length
  let stateIds := (List.range (numTransitions + 1)).map fun i => mkIdent (Name.mkSimple s!"st{i}")

  let sorts ← mod.uninterpretedParamIdents
  let theoryId := mkIdent `th
  let theoryT ← mod.theoryStx
  let stateT ← `(term| $(mkIdent stateName) ($fieldAbstractDispatcher $sorts*))
  let rtsExpr ← `(term| @$assembledRTS $sorts*)
  let ctx : TraceElabCtx := { mod, rtsExpr, theoryId, theoryT, stateT, sorts }

  let initAssertion ← `(term|
    ($rtsExpr).$(mkIdent `assumptions) $theoryId ∧
    (($rtsExpr).$(mkIdent `init) $theoryId $(stateIds.head!)))
  let initState : TraceElabState := { states := stateIds, assertions := #[initAssertion] }
  let finalState ← expandedSpec.foldlM (processLine ctx) initState

  let mut assertions := finalState.assertions
  if let some m := maxSteps? then
    let steps ← finalState.stutters.mapM fun s => `(term| (if $s = true then 0 else 1))
    let some first := steps[0]? | throwError "bug: a bound on the steps of a trace without stutters"
    let total ← steps[1:].foldlM (fun acc t => `(term| $acc + $t)) first
    assertions := assertions.push (← `(term| ($total : Nat) ≤ $(quote m)))
  let conjunction ← repeatedAnd assertions
  let actionTagBinders ← if mod.actions.isEmpty then pure #[] else mkActionTagBinders
  let allBinders := (← collectModuleBinders mod) ++ actionTagBinders ++ finalState.binders.all
  let bracketedBinders := allBinders.map (·.1)
  let stateNames := stateIds.toArray
  let explicitBinders := allBinders.map (·.2)
  let binderNames := stateNames.map identToBinderIdent

  let statement ← if existential then
    `(∃ $[$explicitBinders]* ($(identToBinderIdent theoryId) : $theoryT) ($[$binderNames]* : $stateT), $conjunction)
  else
    `(∀ $[$bracketedBinders]* ($theoryId:ident : $theoryT) ($[$stateNames]* : $stateT), ¬ $conjunction)
  return (statement, numTransitions)

/-- Elaborate the statement of a trace query, failing on `sorry` and metavariables. -/
def elabTraceStatement (stmt : Term) : TermElabM Expr := do
  let e ← Term.withoutErrToSorry do
    let e ← Term.elabTerm stmt (some (mkSort .zero))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  if e.hasSorry || e.hasMVar || e.hasLevelParam then
    throwError "the statement of the trace query did not elaborate: {e}"
  return e

/-! ## Concrete theories

`sat trace [n] for th { … }` states the trace for `th : M.Theory S₁ … Sₖ`: the sorts are `S₁ … Sₖ`
and the theory is `th`, where the statement without `for` quantifies over both. -/

/-- `e` with its projections of structure values reduced (`fastTh.target` to `1` for
`def fastTh := { target := 1, … }`), and nothing else: literals such as `1 : Fin 2` stay as they
are. lean-smt cannot embed a projection of a constant whose type is `Fin k`. -/
partial def reduceProjections (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    if e.isProj then
      if let some r ← reduceProj? e then return .visit r
    if let .const f _ := e.getAppFn then
      if (← getProjectionFnInfo? f).isSome then
        if let some e' ← unfoldDefinition? e then
          if let some r ← reduceProj? e'.headBeta then return .visit r
    return .done e)

/-- Elaborate the theory of `for th`: its sorts come from its type, `M.Theory S₁ … Sₖ`, and its value
is unfolded to `Theory.mk …`, so that the solver sees the fields' values rather than projections of
a constant. -/
def elabConcreteTheory (mod : Module) (stx : Term) : TermElabM ConcreteTheory := do
  -- The trace statement binds a value parameter like any other variable, so the solver would
  -- choose it rather than take the theory's.
  if mod.parameters.any (·.kind matches .userParameter) then
    throwErrorAt stx "`for` does not support a module with value parameters (`param`) yet"
  let theoryName := mod.name ++ theoryName
  let th ← Term.withoutErrToSorry do
    let th ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars th
  if th.hasSorry || th.hasMVar || th.hasFVar then
    throwErrorAt stx "the theory of `for` did not elaborate to a closed term: {th}"
  let ty ← whnfR (← inferType th)
  unless ty.isAppOfArity theoryName mod.sortParams.size do
    throwErrorAt stx "the theory of `for` must have type `{theoryName}` applied to the module's \
      {mod.sortParams.size} sorts, but it has type {ty}"
  let value ← reduceProjections (← whnf th)
  unless value.isAppOf (theoryName ++ `mk) do
    throwErrorAt stx "the theory of `for` does not reduce to a structure value `{theoryName}.mk …`: \
      {value}"
  return { sorts := ty.getAppArgs, value }

/-- `stmt`, a trace statement `∀ …, ¬ conj` over every theory, for the theory `ct`: the binders of
the module's sorts become `ct.sorts`, those of the module's instances on them become instances
synthesized for `ct.sorts`, and `th` becomes `ct.value`. The other binders stay. -/
def instantiateTraceStatement (mod : Module) (ct : ConcreteTheory) (stmt : Expr) : MetaM Expr := do
  let sortNames := mod.sortParams.map (·.1.name)
  forallTelescope stmt fun xs body => do
    let mut vars : Array Expr := #[]
    let mut vals : Array Expr := #[]
    let mut kept : Array Expr := #[]
    let mut sortsSeen := 0
    for x in xs do
      let d ← x.fvarId!.getDecl
      let ty := d.type.replaceFVars vars vals
      if let some i := sortNames.idxOf? d.userName then
        vars := vars.push x; vals := vals.push ct.sorts[i]!; sortsSeen := sortsSeen + 1
      else if d.userName == `th then
        vars := vars.push x; vals := vals.push ct.value
      else if (← isClass? ty).isSome && !kept.any (ty.containsFVar ·.fvarId!) then
        -- An instance on the module's sorts (`DecidableEq node`, `instantiate tot : TotalOrder node`).
        let some inst ← synthInstance? ty
          | throwError "no instance of {ty} for the sorts of the theory of `for`"
        vars := vars.push x; vals := vals.push inst
      else
        kept := kept.push x
    unless sortsSeen == sortNames.size do
      throwError "bug: the trace statement binds {sortsSeen} of the module's {sortNames.size} sorts"
    let stmt := (← mkForallFVars kept body).replaceFVars vars vals
    if stmt.hasFVar then
      throwError "bug: the trace statement for the theory of `for` has free variables: {stmt}"
    return stmt

/-- The statement of a trace query as `mkTraceStatement` gives it, elaborated, and with `ct?` stated
for that theory: `∃ …, conj` when `existential`, and otherwise `∀ …, ¬ conj`. -/
def mkTraceStatementExpr (mod : Module) (expandedSpec : TraceSpec) (existential : Bool)
    (maxSteps? : Option Nat := none) (ct? : Option ConcreteTheory := none) :
    TermElabM (Expr × Nat) := do
  let (stmt, numTransitions) ← mkTraceStatement mod expandedSpec (existential && ct?.isNone) maxSteps?
  let e ← elabTraceStatement stmt
  let some ct := ct? | return (e, numTransitions)
  let e ← instantiateTraceStatement mod ct e
  return (← if existential then existsOfForallNot e else pure e, numTransitions)

/-- The slots of each segment that the trace `tr` takes a step in (the others stutter), for `spec`
unrolled to `slots`. -/
def segmentSteps (tr : VeilTrace) (spec : TraceSpec) (slots : Array Nat) :
    MetaM (Array (Array Nat)) := do
  let stutter ← tr.stutters
  (segmentStarts spec slots).zip slots |>.mapM fun (first, k) => do
    let mut steps := #[]
    for i in [first:first + k] do
      match stutter[i]? with
      | some true => pure ()
      | some false => steps := steps.push i
      | none => throwError "the solver's model gives no value for {stutterIdent i}"
    return steps

/-- The number of steps of a trace, from the steps of each of its segments. -/
def totalSteps (steps : Array (Array Nat)) : Nat := steps.foldl (· + ·.size) 0

/-- The outcome of the search for the trace of a `sat trace` with segments. -/
structure TraceSearchResult where
  /-- The number of steps of the segments, in all. -/
  length : Nat
  /-- The trace found. -/
  found : VeilTrace
  /-- The slots of each segment that take a step. -/
  steps : Array (Array Nat)
  /-- The statement that no trace has fewer than `length` steps in its segments, with its proof. -/
  minimality : Option (Expr × Expr) := none
  /-- The number of solver queries, and of those that were unsatisfiable. -/
  queries : Nat := 0
  unsatAnswers : Nat := 0

/-- Ask whether a trace exists with at most `m` steps in its segments, segment `j` taking at most
`caps[j]`. Segment `j` is unrolled to `min caps[j] m` slots that are each a step or a stutter, so one
query covers every length (`RelationalTransitionSystem.exists_paddedRun_iff`); when those slots
could take more than `m` steps, the statement also bounds their steps by `m`. Returns the statement
asked, `∀ …, ¬ conj` (for the theory `ct?`, if given), and the slots of each segment. -/
def askTraceBound (mod : Module) (spec : TraceSpec) (caps : Array Nat) (m : Nat)
    (ct? : Option ConcreteTheory := none) : TermElabM (Expr × Array Nat × TraceQueryAnswer) := do
  let slots := caps.map (min · m)
  let total := slots.foldl (· + ·) 0
  let (e, numTransitions) ← mkTraceStatementExpr mod (unrollTraceSpec spec slots true) false
    (maxSteps? := if total > m then some m else none) (ct? := ct?)
  return (e, slots, ← runTraceQuery e numTransitions ct?)

/-- What is known during a search: a trace, and that none has fewer than `lo` steps (`lowerBound`
is the unsatisfiable query at `lo - 1` with its proof). -/
structure TraceSearchState where
  found : VeilTrace
  steps : Array (Array Nat)
  lo : Nat := 0
  lowerBound : Option (Expr × Expr) := none
  queries : Nat := 0
  unsatAnswers : Nat := 0

/-- Shorten the trace of `st` to the shortest.

It asks for at most `b` steps, with `lo ≤ b < hi` (`hi` the length of the trace): a trace (of at most
`b` steps) lowers `hi`, and none raises `lo` to `b + 1`. When they meet, the last unsatisfiable query,
at `hi - 1`, is the proof that the trace is the shortest. `veil.trace.shrink` picks `b`. With
`"linear"`, `b = hi - 1`: a single unsatisfiable query, but as many satisfiable ones as steps the
first trace has too many. With `"binary"`, the first `b` is also `hi - 1`, which settles the common
case of a first trace that is already the shortest with one query; if that finds a shorter trace,
`b` is halfway between `lo` and `hi` from then on. -/
def shrinkTrace (mod : Module) (spec : TraceSpec) (caps : Array Nat) (st : TraceSearchState)
    (ct? : Option ConcreteTheory := none) : TermElabM TraceSearchResult := do
  let binary ← match veil.trace.shrink.get (← getOptions) with
    | "binary" => pure true
    | "linear" => pure false
    | v => throwError "veil.trace.shrink is \"{v}\"; its values are \"binary\" and \"linear\""
  let mut st := st
  let mut halve := false
  while st.lo < totalSteps st.steps do
    let hi := totalSteps st.steps
    let bound := if halve then (st.lo + hi - 1) / 2 else hi - 1
    halve := binary
    let (e, slots, answer) ← askTraceBound mod spec caps bound ct?
    st := { st with queries := st.queries + 1 }
    match answer with
    | .sat tr =>
      let steps ← segmentSteps tr spec slots
      trace[veil.trace.search] "at most {bound} steps: a trace with {totalSteps steps}"
      unless totalSteps steps ≤ bound do
        throwError "a query for at most {bound} steps returned a trace with {totalSteps steps}"
      st := { st with found := tr, steps }
    | .unsat proof =>
      trace[veil.trace.search] "at most {bound} steps: no trace"
      st := { st with lo := bound + 1, lowerBound := some (e, proof),
                      unsatAnswers := st.unsatAnswers + 1 }
    | .failed reason => throwError "the query for at most {bound} steps failed: {reason}"
  let length := totalSteps st.steps
  let minimality := if length > 0 then st.lowerBound else none
  if length > 0 && minimality.isNone then
    throwError "bug: the search for the shortest trace ended without a lower bound"
  return { length, found := st.found, steps := st.steps, minimality,
           queries := st.queries, unsatAnswers := st.unsatAnswers }

/-- Search for a trace within the caps of its segments, and, when `minimal`, shrink it to the
shortest (`shrinkTrace`). The bound on the steps starts at `veil.trace.initialSteps` and doubles
until a trace is found or the bound reaches the sum of the caps; an unsatisfiable answer on the way
is a lower bound for the shrinking. -/
def searchTrace (mod : Module) (spec : TraceSpec) (caps : Array Nat) (minimal : Bool)
    (ct? : Option ConcreteTheory := none) : TermElabM TraceSearchResult := do
  let opts ← getOptions
  let limit := caps.foldl (· + ·) 0
  let mut queries := 0
  let mut unsatAnswers := 0
  let mut lo := 0
  let mut lowerBound : Option (Expr × Expr) := none
  let mut k := min (veil.trace.initialSteps.get opts) limit
  let mut found : Option (VeilTrace × Array (Array Nat)) := none
  while found.isNone do
    let (e, slots, answer) ← askTraceBound mod spec caps k ct?
    queries := queries + 1
    match answer with
    | .sat tr =>
      let steps ← segmentSteps tr spec slots
      trace[veil.trace.search] "at most {k} steps: a trace with {totalSteps steps}"
      found := some (tr, steps)
    | .unsat proof =>
      unsatAnswers := unsatAnswers + 1
      trace[veil.trace.search] "at most {k} steps: no trace"
      lo := k + 1
      lowerBound := some (e, proof)
      if k ≥ limit then
        let raise := if spec.any (· matches .anyActions) then
          "; raise `veil.trace.maxSteps` to search further" else ""
        let bounds := if spec.any (·.isSegment) then
          s!" with {boundsDesc spec (veil.trace.maxSteps.get opts)}" else ""
        throwError "no trace{bounds} exists{raise}"
      k := min (max (2 * k) 1) limit
    | .failed reason => throwError "the query for at most {k} steps failed: {reason}"
  let some (tr, steps) := found | unreachable!
  let st : TraceSearchState := { found := tr, steps, lo, lowerBound, queries, unsatAnswers }
  let result ← if minimal then shrinkTrace mod spec caps st ct? else
    pure { length := totalSteps steps, found := tr, steps, queries, unsatAnswers }
  trace[veil.trace.search] "{result.queries} queries, {result.unsatAnswers} unsatisfiable"
  return result

/-- Prove `stmt` again with `veil.solver`, when it names a solver other than SMT (which gave `proof`):
with `grind`, for example, the theorem needs no trust in SMT. `what` describes the statement. -/
def reproveWithSolver (stmt proof : Expr) (what : MessageData) : TermElabM Expr := do
  let solver := veil.solver.get (← getOptions)
  if solver matches .smt then return proof
  try proveByBmc stmt
  catch ex => throwError "{what}, but `veil_bmc` with `veil.solver` {solver} could not prove it: \
    {ex.toMessageData}"

/-- The name of the action a step of a trace took. -/
private def actionOfLabel (label : Expr) : Name :=
  match label.getAppFn with
  | .const (.str _ act) _ => .mkSimple act
  | _ => `any_action

/-- A `sat trace` command with the explicit steps of the trace found: `steps` has the slots of each
segment that take a step. `forText` is the source of the theory of `for`, if any. -/
def recheckCommand (name : Option Name) (spec : TraceSpec) (tr : VeilTrace)
    (steps : Array (Array Nat)) (forText : Option String := none) : CoreM String := do
  let mut lines := #[]
  let mut j := 0
  for line in spec do
    match line with
    | .anyActions | .anyNOrFewerActions _ =>
      for i in steps[j]! do
        lines := lines.push s!"{actionOfLabel (tr.labelExprs[i - 1]?.getD (mkConst `none))}"
      j := j + 1
    | .action n => lines := lines.push s!"{n}"
    | .anyAction => lines := lines.push "any action"
    | .anyNActions n => lines := lines.push s!"any {n} actions"
    | .anyActionOrStutter _ => pure ()
    | .assertion t => lines := lines.push s!"assert {← PrettyPrinter.ppTerm t}"
  let nameStr := match name with | some n => s!" [{n}]" | none => ""
  let forStr := match forText with | some t => s!" for {t}" | none => ""
  return s!"sat trace{nameStr}{forStr} \{\n" ++ "".intercalate (lines.toList.map (s!"  {·}\n")) ++ "}"

/-- The trace widget's input for `tr` without its stutters (`isExpectedSat`: a trace a `sat trace`
asked for, otherwise a counterexample), and the trace as text. -/
def traceDisplay (tr : VeilTrace) (isExpectedSat : Bool) : MetaM (Json × String) := do
  let json ← unsafe (← tr.withoutStutters).toModelCheckingResultJson isExpectedSat
  return (json, Veil.TraceDisplay.formatTrace (json.getObjValD "trace"))

/-- Show the trace widget, with the input `traceDisplay` gave, at `stx`. -/
def showTraceWidget (stx : Syntax) (json : Json) : CommandElabM Unit := do
  let props : TraceDisplayProps := { result := json, layout := "vertical", kind := .symbolicTrace }
  let html := ProofWidgets.Html.ofComponent TraceDisplayViewer props #[]
  liftCoreM <| Widget.savePanelWidgetInfo (hash HtmlDisplayPanel.javascript)
    (return json% { html: $(← Server.rpcEncode html) }) stx

/-- The theory a trace command is stated for (`for th`): its value, and its source for messages. -/
structure TraceFor where
  concrete : ConcreteTheory
  text : String

/-- " with `n` steps in its segments", for a trace with segments; nothing for one without. -/
private def stepsInSegments (spec : TraceSpec) (n : Nat) : String :=
  if spec.any (·.isSegment) then
    s!" with {n} {if n == 1 then "step" else "steps"} in {segmentsDesc spec}"
  else ""

/-- " for th", for a trace stated for a theory. -/
private def forDesc (for? : Option TraceFor) : String :=
  match for? with | some f => s!" for {f.text}" | none => ""

/-- Elaborate `sat trace [name] (minimal)? (for th)? { … }` with segments, or with `for`: search for
the trace, and add the theorem `name` (the trace exists, with the steps found in each segment,
proved by replaying the trace found) and, with `minimal`, `name_minimal` (no trace has fewer steps
in its segments). -/
def elabTraceSearch (name : Option Name) (minimal : Bool) (spec : TraceSpec)
    (for? : Option TraceFor := none) : CommandElabM Unit := do
  let stx ← getRef
  let mod ← getCurrentModule
  let ct? := for?.map (·.concrete)
  let caps := segmentCaps spec (veil.trace.maxSteps.get (← getOptions))
  let (result, existence?, recheck, (traceJson, traceText)) ← Command.runTermElabM fun _ => do
    let mut result ← searchTrace mod spec caps minimal ct?
    -- The search asks SMT, which gives the traces. The theorem follows `veil.solver`.
    if let some (stmt, proof) := result.minimality then
      let proof ← reproveWithSolver stmt proof m!"no trace has fewer than {result.length} \
        {if result.length == 1 then "step" else "steps"} in {segmentsDesc spec}"
      result := { result with minimality := some (stmt, proof) }
    -- The existence theorem: the trace found, without its stutters, replayed. The kernel checks
    -- the replay, so the theorem does not depend on the solver.
    let existence? ← name.mapM fun _ => do
      let counts := result.steps.map (·.size)
      let (stmt, _) ← mkTraceStatementExpr mod (unrollTraceSpec spec counts false) true (ct? := ct?)
      let tr ← result.found.withoutStutters
      let mv ← mkFreshExprMVar stmt
      let goals ← Tactic.run mv.mvarId! (replayTrace mod tr mv.mvarId!)
      unless goals.isEmpty do throwError "bug: replaying the trace left goals"
      return (stmt, ← instantiateMVars mv)
    let recheck ← recheckCommand name spec result.found result.steps (for?.map (·.text))
    return (result, existence?, recheck, ← traceDisplay result.found true)
  if let (some n, some (stmt, proof)) := (name, existence?) then
    liftCoreM <| addDecl <| .thmDecl
      { name := (← getCurrNamespace) ++ n, levelParams := [], «type» := stmt, value := proof }
  let mut minimalityMsg := ""
  if minimal then
    match name, result.minimality with
    | some n, some (stmt, proof) =>
      let declName := (← getCurrNamespace) ++ n.appendAfter "_minimal"
      liftCoreM <| addDecl <| .thmDecl
        { name := declName, levelParams := [], «type» := stmt, value := proof }
      minimalityMsg := s!", and none shorter ({n.appendAfter "_minimal"})"
    | none, some _ => minimalityMsg := ", and none shorter"
    | _, none => minimalityMsg := ", the least possible"
  showTraceWidget stx traceJson
  logInfoAt stx m!"Found a trace{stepsInSegments spec result.length}{forDesc for?}{minimalityMsg}\
    . Solver queries: {result.queries}, unsatisfiable: {result.unsatAnswers}.\n\
    {traceText}\nRe-check with:\n{recheck}"

/-- Elaborate `unsat trace [name] (for th)? { … }` with segments, or with `for`: one query unrolls each
segment to its cap in slots, each a step or a stutter, so it covers every length within the caps.
Unsatisfiable: add the theorem `name`, that no such trace exists. Satisfiable: report the
counterexample, shortened to the shortest with `veil.trace.findShortestCounterexample`. -/
def elabTraceRefute (name : Option Name) (spec : TraceSpec) (for? : Option TraceFor := none) :
    CommandElabM Unit := do
  let stx ← getRef
  let mod ← getCurrentModule
  let ct? := for?.map (·.concrete)
  let maxSteps := veil.trace.maxSteps.get (← getOptions)
  let segments := spec.any (·.isSegment)
  let shortest := segments && veil.trace.findShortestCounterexample.get (← getOptions)
  let caps := segmentCaps spec maxSteps
  let limit := caps.foldl (· + ·) 0
  let bounds := if segments then s!" with {boundsDesc spec maxSteps}" else ""
  let outcome ← Command.runTermElabM fun _ => do
    let (stmt, slots, answer) ← askTraceBound mod spec caps limit ct?
    match answer with
    | .unsat proof =>
      trace[veil.trace.search] "at most {limit} steps: no trace"
      let proof ← reproveWithSolver stmt proof m!"no trace{bounds} exists"
      return Sum.inl (stmt, proof)
    | .sat tr =>
      let steps ← segmentSteps tr spec slots
      trace[veil.trace.search] "at most {limit} steps: a trace with {totalSteps steps}"
      let st : TraceSearchState := { found := tr, steps, queries := 1 }
      -- The shortening proves no theorem, so its unsatisfiable answers need no proof.
      let result ← if shortest then
          withOptions (veil.smt.trust.set · true) <| shrinkTrace mod spec caps st ct?
        else pure { length := totalSteps steps, found := tr, steps, queries := 1 }
      trace[veil.trace.search] "{result.queries} queries, {result.unsatAnswers} unsatisfiable"
      return Sum.inr (result, ← recheckCommand none spec result.found result.steps
        (for?.map (·.text)), ← traceDisplay result.found false)
    | .failed reason => throwError "the query for at most {limit} steps failed: {reason}"
  match outcome with
  | .inl (stmt, proof) =>
    let mut declMsg := ""
    if let some n := name then
      liftCoreM <| addDecl <| .thmDecl
        { name := (← getCurrNamespace) ++ n, levelParams := [], «type» := stmt, value := proof }
      declMsg := s!" ({n})"
    logInfoAt stx m!"No trace{bounds}{forDesc for?}{declMsg}."
  | .inr (result, recheck, (traceJson, traceText)) =>
    showTraceWidget stx traceJson
    let logViolation := if veil.violationIsError.get (← getOptions) then logErrorAt stx else logInfoAt stx
    let shortestMsg := if shortest then ", the shortest" else ""
    logViolation m!"Counterexample{stepsInSegments spec result.length}{forDesc for?}{shortestMsg}. \
      Solver queries: {result.queries}, unsatisfiable: {result.unsatAnswers}.\n\
      {traceText}\nRe-check with:\n{recheck}"

/-- Elaborate the trace command at the current ref. Its widget shows the result while the solver
runs, through `withStreamingInfo`, so the elaborator that calls this is `@[incremental]`. -/
def elabTraceSpec (r : TSyntax `expected_smt_result) (name : Option (TSyntax `ident))
    (minimal : Bool) (forTheory : Option Term) (spec : TSyntax `Veil.traceSpec)
    (pf : Option (TSyntax `term)) : CommandElabM Unit := do
  let stx ← getRef
  withStreamingInfo stx do
  let mod ← getCurrentModule (errMsg := "trace commands can only be used inside a Veil module")
  let mod ← mod.ensureVerificationSpec stx

  -- Determine if this is a sat or unsat trace query
  let isExpectedSat := r.raw.isOfKind ``expected_sat

  let parsedSpec ← parseTraceSpec spec
  if minimal && !isExpectedSat then
    throwError "`minimal` applies to `sat trace`; a failing `unsat trace` reports the shortest \
      counterexample unless `veil.trace.findShortestCounterexample` is false"
  -- `for th`: the trace is stated for that theory. Such a trace, like one with segments, asks the
  -- solver itself and proves its own theorems.
  let for? ← forTheory.mapM fun t => do
    let concrete ← Command.runTermElabM fun _ => elabConcreteTheory mod t
    return { concrete, text := (← liftCoreM <| PrettyPrinter.ppTerm t).pretty : TraceFor }
  if parsedSpec.any (·.isSegment) || for?.isSome then
    if pf.isSome then
      throwError "a trace with `any actions`, `any n or fewer actions` or `for` proves its own \
        theorems; remove the proof"
    if minimal && !parsedSpec.any (·.isSegment) then
      throwError "`minimal` needs an `any actions` or `any n or fewer actions` line"
    if isExpectedSat then
      return ← elabTraceSearch (name.map (·.getId)) minimal parsedSpec for?
    else
      return ← elabTraceRefute (name.map (·.getId)) parsedSpec for?
  if minimal then throwError "`minimal` needs an `any actions` or `any n or fewer actions` line"

  -- Build the trace specification
  let (assertion, numTransitions, vcName) ← Command.runTermElabM fun _ => do
    let vcName ← match name with | some n => pure n.getId | none => mkFreshUserName `trace
    -- A proof given by the user proves the query's claim: for `sat`, that the trace exists.
    -- Without a proof, the statement is the one the solver refutes, `∀ …, ¬ conj`, for both
    -- kinds of query: `sat` expects a model and `unsat` expects none.
    let (assertion, numTransitions) ← mkTraceStatement mod (parsedSpec.flatMap expandTraceLine)
      (existential := isExpectedSat && pf.isSome)
    return (assertion, numTransitions, vcName)

  match pf with
  | some proofTerm =>
    -- Generate a theorem for manual debugging
    let thmName := mkIdent vcName
    -- Not in parallel: proofs that ask the solver for a model (`veil_trace_witness`) need the main
    -- thread (see `Veil/Core/Tools/ModelChecker/Symbolic/TraceWitness.lean`).
    elabCommand (← `(set_option Elab.async false in theorem $thmName : $assertion := $proofTerm))
  | none =>
    -- Use VCManager with automatic discharger
    let vcStatement ← mkTraceVCStatement mod vcName assertion
    let metadata := mkTraceVCMetadata isExpectedSat numTransitions (some vcName) (some assertion)
    -- Filter for matching trace VCs
    let vcFilter := (· == metadata)
    -- Check if a VC with this name already exists (avoid duplicate work)
    let _ ← Verifier.withVCManager fun ref => do
      let mgr ← ref.get
      if let some existingId := mgr.findVCByFilter vcFilter then
        return existingId
      -- Add VC and discharger atomically
      let (mgr', vcId) := mgr.addVC ⟨vcStatement, metadata⟩ {} #[]
      let mgr'' ← mgr'.mkAddDischarger vcId (TraceDischarger.fromAssertion numTransitions isExpectedSat)
      ref.set mgr''
      return vcId

    -- Start async verification with logging callback
    let managerId ← Verifier.runFilteredAsyncWithManagerId vcFilter (logTraceResults stx isExpectedSat vcName vcFilter)

    -- Display streaming widget (shows progress then trace widget)
    displayTraceStreamingResults stx managerId isExpectedSat vcName vcFilter


@[incremental] elab_rules : command
  | `(command| $r:expected_smt_result trace $[[ $name ]]? $[$m:traceMinimal]? $[$f:traceFor]?
      { $spec:traceSpec } $[$pf:term]?) =>
    -- `traceFor` is `" for " term:max`.
    elabTraceSpec r name m.isSome (f.map (⟨·.raw[1]⟩)) spec pf

end Veil
