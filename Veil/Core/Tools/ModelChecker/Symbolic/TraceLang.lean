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
  /-- The stutter flags of the slots so far, with their segments. -/
  stutters : Array (Nat × Ident) := #[]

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
private def processTransition (ctx : TraceElabCtx) (curr next : TSyntax `term) (trIdx : Nat)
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
      stutters := stutters.push (seg, stutter)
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
    -- The steps of each segment, `0 + s₁ + … + sₖ`: `TraceReachability.slotSteps` unfolds to it.
    let segments := finalState.stutters.foldl (init := #[]) fun (acc : Array (Nat × Array Ident)) (seg, s) =>
      match acc.back? with
      | some (seg', ss) => if seg' == seg then acc.pop.push (seg, ss.push s) else acc.push (seg, #[s])
      | none => #[(seg, #[s])]
    let zero ← `(term| (0 : Nat))
    let segSums ← segments.mapM fun (_, ss) =>
      ss.foldlM (fun acc s => `(term| $acc + (if $s = true then 0 else 1))) zero
    let some first := segSums[0]? | throwError "bug: a bound on the steps of a trace without stutters"
    let total ← segSums[1:].foldlM (fun acc t => `(term| $acc + $t)) first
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

/-! ## Reachability statements

The theorems of a trace with segments are stated over `RelationalTransitionSystem.reachableIn` and
`RelationalTransitionSystem.stepsIn`, line by line of the spec, without the slots, tags and stutters
of the query the solver is asked:

* an initial state: `sys.assumptions th ∧ sys.init th st0`;
* a segment: `sys.stepsIn th st k st'`, where `k` is the number of steps it takes; a segment that
  starts the trace is `sys.reachableIn th k st'` instead, and has no initial state before it;
* `any action`: `sys.next th st st'`; `any n actions`: `sys.stepsIn th st n st'`;
* an action `a`: `∃ args, sys.tr th st (Label.a args) st'`;
* `assert P`: `P` in the current state.

Each theorem is proved from the theorem of the unrolled query (`proveReachForall`,
`proveReachExists`), so the kernel checks the connection. -/

/-- What a reachability statement says about the number of steps of the segments. -/
inductive SegmentSteps where
  /-- Segment `j` takes `counts[j]` steps: the existence theorem. -/
  | exactly (counts : Array Nat)
  /-- Fewer than `n` steps in all, segment `j` at most `caps[j]`: the minimality theorem. -/
  | below (n : Nat) (caps : Array Nat)
  /-- Segment `j` takes at most `caps[j]` steps: the theorem of an `unsat trace`. -/
  | within (caps : Array Nat)

/-- `n` in subscript digits. -/
private def subscriptDigits (n : Nat) : String :=
  String.ofList <| (toString n).toList.map fun c => Char.ofNat (c.toNat - '0'.toNat + 0x2080)

/-- The variables for the number of steps of the segments: `k`, or `k₁ … kₘ` for several. -/
def segmentStepsIdents (numSegments : Nat) : Array Ident :=
  if numSegments == 1 then #[mkIdent `k]
  else (Array.range numSegments).map fun j => mkIdent (Name.mkSimple s!"k{subscriptDigits (j + 1)}")

/-- The state `st{i}`. -/
private def stIdent (i : Nat) : Ident := mkIdent (Name.mkSimple s!"st{i}")

/-- Whether `n` is the name of a state, `st{i}`. -/
private def isStateName (n : Name) : Bool :=
  match n with
  | .str .anonymous s => s.startsWith "st" && !(s.drop 2).isEmpty && (s.drop 2).all Char.isDigit
  | _ => false

/-- The hypotheses on the numbers of steps `ks` of the segments. A segment's cap is left out when
the bound on all the steps implies it. -/
private def segmentStepsHyps (ks : Array Ident) : SegmentSteps → TermElabM (Array Term)
  | .exactly _ => pure #[]
  | .below n caps => do
    let k₀ : Ident := ks[0]?.getD (mkIdent `k)
    let total ← ks[1:].toArray.foldlM (init := (k₀ : Term)) fun acc k => `(term| $acc + $k)
    let mut hyps := #[← `(term| $total < $(quote n))]
    for h : j in [:caps.size] do
      if caps[j] + 1 < n then hyps := hyps.push (← `(term| $(ks[j]?.getD (mkIdent `k)) ≤ $(quote caps[j])))
    return hyps
  | .within caps => caps.mapIdxM fun j c => `(term| $(ks[j]?.getD (mkIdent `k)) ≤ $(quote c))

/-- The reachability statement of `spec` (see above): `∃ …, chain` when `existential`, and otherwise
`∀ … ks, hyps → ∀ states, ¬ chain`. -/
def mkReachStatement (mod : Module) (spec : TraceSpec) (steps : SegmentSteps) (existential : Bool) :
    TermElabM Term := do
  let sorts ← mod.uninterpretedParamIdents
  let theoryId := mkIdent `th
  let theoryT ← mod.theoryStx
  let stateT ← `(term| $(mkIdent stateName) ($fieldAbstractDispatcher $sorts*))
  let rtsExpr ← `(term| @$assembledRTS $sorts*)
  let ctx : TraceElabCtx := { mod, rtsExpr, theoryId, theoryT, stateT, sorts }
  let ks := segmentStepsIdents (spec.filter (·.isSegment)).length
  let leading := spec.head?.any (·.isSegment)
  let mut states : Array Ident := #[]
  let mut conj : Array Term := #[]
  let mut i := 0
  let mut cur := stIdent 0
  if !leading then
    states := states.push cur
    conj := conj.push (← `(term| ($rtsExpr).$(mkIdent `assumptions) $theoryId ∧
      ($rtsExpr).$(mkIdent `init) $theoryId $cur))
  let mut j := 0
  for line in spec do
    if let .assertion t := line then
      conj := conj.push (← processAssertion ctx cur t)
      continue
    i := i + 1
    let next := stIdent i
    states := states.push next
    match line with
    | .action a =>
      let some act := mod.actions.find? (·.name == a)
        | throwError s!"action '{a}' not found. Available: {mod.actions.map (·.name)}"
      let (_, params) ← mod.declarationAllParams act.name act.declarationKind
      let args := params.map (mkIdent ·.name)
      let tr ← `(term| ($rtsExpr).$(mkIdent `tr) $theoryId $cur ($(mkIdent (labelTypeName ++ a)) $args*) $next)
      conj := conj.push (← params.foldrM (init := tr) fun p body =>
        `(term| ∃ ($(mkIdent p.name):ident : $(p.type)), $body))
    | .anyAction => conj := conj.push (← `(term| ($rtsExpr).$(mkIdent `next) $theoryId $cur $next))
    | .anyNActions n =>
      conj := conj.push (← `(term| ($rtsExpr).$(mkIdent `stepsIn) $theoryId $cur $(quote n) $next))
    | .anyActions | .anyNOrFewerActions _ =>
      let k : Term ← match steps with
        | .exactly counts => `(term| ($(quote counts[j]!) : Nat))
        | _ => pure ks[j]!
      if leading && j == 0 then
        conj := conj.push (← `(term| ($rtsExpr).$(mkIdent `reachableIn) $theoryId $k $next))
      else
        conj := conj.push (← `(term| ($rtsExpr).$(mkIdent `stepsIn) $theoryId $cur $k $next))
      j := j + 1
    | .anyActionOrStutter _ | .assertion _ => throwError "bug: an unrolled line in a trace spec: {line}"
    cur := next
  let chain ← repeatedAnd conj
  let modBinders ← collectModuleBinders mod
  let exBinders := modBinders.map (·.2)
  let allBinders := modBinders.map (·.1)
  let stateBinders := states.map identToBinderIdent
  if existential then
    `(∃ $[$exBinders]* ($(identToBinderIdent theoryId) : $theoryT) ($[$stateBinders]* : $stateT), $chain)
  else
    let body ← `(∀ ($[$states]* : $stateT), ¬ $chain)
    let body ← (← segmentStepsHyps ks steps).foldrM (fun h b => `($h → $b)) body
    if steps matches .exactly _ || ks.isEmpty then
      `(∀ $[$allBinders]* ($theoryId:ident : $theoryT), $body)
    else
      `(∀ $[$allBinders]* ($theoryId:ident : $theoryT) ($[$ks]* : Nat), $body)

/-- The reachability statement of `spec`, elaborated, and for the theory `ct?` if given. -/
def mkReachStatementExpr (mod : Module) (spec : TraceSpec) (steps : SegmentSteps)
    (existential : Bool) (ct? : Option ConcreteTheory := none) : TermElabM Expr := do
  let e ← elabTraceStatement (← mkReachStatement mod spec steps (existential && ct?.isNone))
  let some ct := ct? | return e
  let e ← instantiateTraceStatement mod ct e
  if existential then existsOfForallNot e else pure e

/-- The names of the leading `∀` binders of `e`. -/
private partial def forallBinderNames (e : Expr) (acc : Array Name := #[]) : Array Name :=
  match e with
  | .forallE n _ b _ => forallBinderNames b (acc.push n)
  | .mdata _ e => forallBinderNames e acc
  | _ => acc

/-- The names of the leading `∃` binders of `e`. -/
private partial def existsBinderNames (e : Expr) (acc : Array Name := #[]) : Array Name :=
  match e.consumeMData.getAppFnArgs with
  | (``Exists, #[_, .lam n _ b _]) => existsBinderNames b (acc.push n)
  | _ => acc

/-- `⟨x₁, …, xₙ⟩`, or `x₁` alone. -/
private def anonymousTuple (xs : Array Term) : TermElabM Term :=
  if h : xs.size = 1 then pure xs[0] else `(⟨$xs,*⟩)

/-- `obtain ⟨x₁, …, xₙ⟩ := e`, or `have x₁ := e` for one. -/
private def obtainTuple (xs : Array Ident) (e : Term) : TermElabM (TSyntax `tactic) := do
  if h : xs.size = 1 then return ← `(tactic| have $(xs[0]) := $e)
  let pats ← xs.mapM fun x => `(Lean.Parser.Tactic.rcasesPatLo| $x:ident)
  `(tactic| obtain ⟨$[$pats],*⟩ := $e)

/-- The context for the transitions in a proof about the trace of `mod`: the sorts and the theory are
those the proof has, the module's variables or those of `ct?`. -/
private def proofTraceCtx (mod : Module) (ct? : Option ConcreteTheory) : TermElabM TraceElabCtx := do
  -- The sorts are the module's sort variables; for `ct?`, the proof binds them to its sorts (`sortLets`).
  let sorts := (← mod.uninterpretedParamIdents).map (⟨·.raw⟩ : Ident → Term)
  let theoryId ← match ct? with
    | some ct => Term.exprToSyntax ct.value
    | none => pure (mkIdent `th : Term)
  return { mod, rtsExpr := ← `(term| @$assembledRTS $sorts*), theoryId, theoryT := ← `(term| _),
           stateT := ← `(term| _), sorts := #[] }

/-- The names of the binders `processTransition` gives slot `trIdx` of any action, without its stutter
flag: its tag, and the arguments of each action (as `mkParamBinders` names them). -/
private def slotBinderNames (mod : Module) (trIdx : Nat) : TermElabM (Array Name) := do
  let mut names := #[Name.mkSimple s!"_tr{trIdx}_tag"]
  for act in mod.actions do
    let (_, params) ← mod.declarationAllParams act.name act.declarationKind
    for h : idx in [:params.size] do
      names := names.push (Name.mkSimple s!"_tr{trIdx}_act_{act.name}_arg{idx}_{params[idx].name}")
  return names

/-- A tactic as a tactic sequence. -/
private def seqOf (tac : TSyntax `tactic) : TermElabM (TSyntax ``Lean.Parser.Tactic.tacticSeq) :=
  `(Lean.Parser.Tactic.tacticSeq| $tac:tactic)

/-- For the theory `ct?`, tactics that bind the module's sort variables to its sorts, so that the
types of the actions' arguments, which mention the sort variables, mean the theory's sorts. -/
private def sortLets (mod : Module) (ct? : Option ConcreteTheory) : TermElabM (Array (TSyntax `tactic)) := do
  let some ct := ct? | return #[]
  let sortIdents ← mod.uninterpretedParamIdents
  unless sortIdents.size == ct.sorts.size do
    throwError "bug: the module has {sortIdents.size} sorts, and the theory of `for` {ct.sorts.size}"
  (sortIdents.zip ct.sorts).mapM fun (x, s) => do
    `(tactic| let $x:ident := $(← Term.exprToSyntax s))

/-- The constructor of the module's tag type for action `a`. -/
private def tagMember (a : Name) : Ident := mkIdent (actionTagEnumInstName ++ a)

/-- `Or.inr (… (Or.inl x))`: the proof of the `i`-th of `n` disjuncts, `repeatedOr` style. -/
private def injectDisjunct (i n : Nat) (x : Term) : TermElabM Term := do
  let mut pf ← if i + 1 == n then pure x else `(Or.inl $x)
  for _ in [:i] do pf ← `(Or.inr $pf)
  return pf

/-- A tactic that proves `∃ tag args, disj` (the slot `trIdx` of any action, as `processTransition`
states it, with `stutter?` the value of its stutter flag) from `hstep`, a proof that the slot steps
(`sys.next th a b`), or with a stutter flag from `hslot` (`padded_slot`). -/
private def slotWitnessTactic (mod : Module) (hstep : Term) (stutter? : Option (Term × Ident × Term)) :
    TermElabM (TSyntax `tactic) := do
  let acts := mod.actions
  let paramsOf ← acts.mapM fun act => do
    return (← mod.declarationAllParams act.name act.declarationKind).2
  -- The witness for action `ai`, with the arguments `xs` of its label.
  let witness (ai : Nat) (xs : Array Ident) (proof : Term) : TermElabM Term := do
    let mut ws : Array Term := #[tagMember acts[ai]!.name]
    for bi in [:acts.size] do
      for pi in [:paramsOf[bi]!.size] do
        ws := ws.push (← if bi == ai then pure (xs[pi]! : Term) else `(default))
    `(⟨$(ws.push proof),*⟩)
  let hl := mkIdent `hl
  let mut alts : Array (TSyntax `rcasesPat) := #[]
  let mut exacts : Array (TSyntax `tactic) := #[]
  for ai in [:acts.size] do
    let xs := (Array.range paramsOf[ai]!.size).map fun pi => mkIdent (Name.mkSimple s!"x{pi}")
    let pats ← xs.mapM fun x => `(Lean.Parser.Tactic.rcasesPatLo| $x:ident)
    alts := alts.push (← `(rcasesPat| ⟨$[$pats],*⟩))
    let inner ← injectDisjunct ai acts.size (← `(⟨rfl, $hl⟩))
    let proof ← match stutter? with
      | some (_, hu, _) => `(Or.inr ⟨$hu, $inner⟩)
      | none => pure inner
    exacts := exacts.push (← `(tactic| exact $(← witness ai xs proof)))
  let med ← `(Lean.Parser.Tactic.rcasesPatMed| $[$alts]|*)
  let lo ← `(Lean.Parser.Tactic.rcasesPatLo| $med:rcasesPatMed)
  let l := mkIdent `l
  let stepTac ← `(tactic| (obtain ⟨$l:ident, $hl:ident⟩ := $hstep; rcases $l:ident with $lo; $[$exacts];*))
  let some (hslot, hu, stVal) := stutter? | return stepTac
  let stutterWitness ← do
    let mut ws : Array Term := #[tagMember acts[0]!.name]
    for ps in paramsOf do for _ in ps do ws := ws.push (← `(default))
    `(⟨$(ws.push (← `(Or.inl ⟨$hu, ($hslot).2 $hu⟩))),*⟩)
  -- `hstep` is `(hslot).1 hu`, about `hu`; the first case is the step, the second the stutter.
  `(tactic| (rcases Bool.eq_false_or_eq_true $stVal with $hu:ident | $hu:ident; exact $stutterWitness; $stepTac))

/-- Prove `clean`, the reachability statement `∀ …, ¬ chain` of `spec` (`.below` or `.within`), from
`proof` of the unrolled query `∀ …, ¬ conj` that the solver refuted: the spec with segment `j`
unrolled to `slots[j]` slots, a step or a stutter each, and with their steps bounded by `bound?` in all
when that is given. -/
def proveReachForall (mod : Module) (spec : TraceSpec) (slots : Array Nat) (bound? : Option Nat)
    (ct? : Option ConcreteTheory) (clean unrolled proof : Expr) : TermElabM Expr := do
  let ctx ← proofTraceCtx mod ct?
  let ks := segmentStepsIdents slots.size
  let introNames := (forallBinderNames clean).mapIdx fun i n =>
    if n.hasMacroScopes || n.isAnonymous then Name.mkSimple s!"hb{i}" else n
  let hc := mkIdent `hc
  let c (i : Nat) : Ident := mkIdent (Name.mkSimple s!"c{i}")
  let mut tacs : Array (TSyntax `tactic) := #[]
  let mut vals : Std.HashMap Name Term := {}
  let mut conj : Array Term := #[]
  let mut ci := 0
  let mut t := 1
  let mut u := 0
  let mut i := 0
  let mut cur : Term := stIdent 0
  let mut boundTerms : Array (Ident × Nat) := #[]
  -- The start: an initial state, or a leading segment from one.
  let leading := spec.head?.any (·.isSegment)
  let mut leadingPath : Option Term := none
  if leading then
    let (σ₀, has, hinit, hp) := (mkIdent `σ₀, mkIdent `has, mkIdent `hinit, mkIdent `hp)
    tacs := tacs.push (← `(tactic| obtain ⟨$σ₀:ident, $has:ident, $hinit:ident, $hp:ident⟩ :=
      ($(mkIdent ``RelationalTransitionSystem.reachableIn_iff_stepsIn) _ _ _ _).1 $(c 0)))
    conj := conj.push (← `(⟨$has, $hinit⟩))
    cur := σ₀
    leadingPath := some hp
    ci := 1
  else
    conj := conj.push (c 0)
    ci := 1
  vals := vals.insert `st0 cur
  let mut j := 0
  for line in spec do
    match line with
    | .assertion _ =>
      conj := conj.push (c ci)
      ci := ci + 1
    | .action a =>
      let some act := mod.actions.find? (·.name == a) | throwError "bug: unknown action {a}"
      let (_, params) ← mod.declarationAllParams act.name act.declarationKind
      let argNames := params.mapIdx fun idx p => Name.mkSimple s!"_tr{t}_arg{idx}_{p.name}"
      let h := mkIdent (Name.mkSimple s!"h{t}")
      tacs := tacs.push (← obtainTuple ((argNames.map mkIdent).push h) (c ci))
      for n in argNames do vals := vals.insert n (mkIdent n)
      vals := vals.insert (Name.mkSimple s!"_tr{t}_tag") (tagMember a)
      conj := conj.push (← `(⟨rfl, $h⟩))
      i := i + 1
      cur := stIdent i
      u := u + 1
      vals := vals.insert (Name.mkSimple s!"st{u}") cur
      t := t + 1
      ci := ci + 1
    | .anyAction | .anyNActions _ | .anyActions | .anyNOrFewerActions _ =>
      -- A path from `cur` to `next` of `k` steps, unrolled to `S` slots (stutters after `k`).
      i := i + 1
      let next : Term := stIdent i
      let (path, k, S, stutter) ← match line with
        | .anyAction => pure ((c ci : Term), (none : Option Ident), 1, false)
        | .anyNActions n => pure ((c ci : Term), none, n, false)
        | _ =>
          let path := if leading && j == 0 then leadingPath.get! else (c ci : Term)
          pure (path, ks[j]?, slots[j]!, true)
      if !(leading && j == 0 && line.isSegment) then ci := ci + 1
      let f := mkIdent (Name.mkSimple s!"f{i}")
      let hf0 := mkIdent (Name.mkSimple s!"hf0_{i}")
      let hs := mkIdent (Name.mkSimple s!"hs{i}")
      let he := mkIdent (Name.mkSimple s!"he{i}")
      if line matches .anyAction then
        -- One step, `sys.next th cur next`.
        let h := mkIdent (Name.mkSimple s!"h{t}")
        let (disj, binders) ← processTransition ctx cur next t .anyAction
        let idents := (← slotBinderNames mod t).map mkIdent
        unless idents.size == binders.all.size do
          throwError "bug: {idents.size} names for the {binders.all.size} binders of slot {t}"
        let pats ← (idents.push h).mapM fun x => `(Lean.Parser.Tactic.rcasesPatLo| $x:ident)
        let exBinders := binders.all.map (·.2)
        tacs := tacs.push (← `(tactic| obtain ⟨$[$pats],*⟩ :
          ∃ $[$exBinders]*, $disj := by $(← seqOf (← slotWitnessTactic mod path none))))
        for x in idents do vals := vals.insert x.getId x
        conj := conj.push h
        t := t + 1
        u := u + 1
        vals := vals.insert (Name.mkSimple s!"st{u}") next
      else
        tacs := tacs.push (← `(tactic| obtain ⟨$f:ident, $hf0:ident, $hs:ident, $he:ident⟩ :=
          $(mkIdent ``RelationalTransitionSystem.stepsIn_padded) _ _ $path))
        if S == 0 then
          let e := mkIdent (Name.mkSimple s!"e{i}")
          tacs := tacs.push (← `(tactic| have $e : $next = $cur := ($he 0 (by omega)).symm.trans $hf0))
          tacs := tacs.push (← `(tactic| subst $(stIdent i):ident))
        else
          for p in [:S] do
            let a ← if p == 0 then pure cur else `($f $(quote p))
            let b ← if p + 1 == S then pure next else `($f $(quote (p + 1)))
            let ha ← if p == 0 then `(($hf0).symm) else `(rfl)
            let hb ← if p + 1 == S then `(($he $(quote S) (by omega)).symm) else `(rfl)
            let hslot := mkIdent (Name.mkSimple s!"hslot{t}")
            tacs := tacs.push (← `(tactic| have $hslot :=
              $(mkIdent `Veil.TraceReachability.padded_slot) $hs $he $(quote p) (a := $a) (b := $b) $ha $hb))
            let h := mkIdent (Name.mkSimple s!"h{t}")
            let hu := mkIdent (Name.mkSimple s!"hu{t}")
            let line' := if stutter then TraceSpecLine.anyActionOrStutter j else .anyAction
            let (disj, binders) ← processTransition ctx a b t line'
            let idents := (← slotBinderNames mod t).map mkIdent
            -- The stutter flag, the last binder of a slot of a segment, is given its value below.
            let exBinders := (if stutter then binders.all.pop else binders.all).map (·.2)
            unless idents.size == exBinders.size do
              throwError "bug: {idents.size} names for the {exBinders.size} binders of slot {t}"
            let pats ← (idents.push h).mapM fun x => `(Lean.Parser.Tactic.rcasesPatLo| $x:ident)
            if stutter then
              let some k := k | throwError "bug: a segment without its number of steps"
              let st := mkIdent (Name.mkSimple s!"_tr{t}_stutter")
              let stVal ← `(decide ($k ≤ $(quote p)))
              let step ← `(($hslot).1 $hu)
              tacs := tacs.push (← `(tactic| obtain ⟨$[$pats],*⟩ :
                ∃ $[$exBinders]*, let $st : Bool := $stVal; $disj :=
                  by $(← seqOf (← slotWitnessTactic mod step (some (hslot, hu, stVal))))))
              vals := vals.insert st.getId stVal
              conj := conj.push h
              if p > 0 then conj := conj.push (← `($(mkIdent `Veil.TraceReachability.stutter_succ)))
            else
              let step ← `(($hslot).1 (by decide))
              tacs := tacs.push (← `(tactic| obtain ⟨$[$pats],*⟩ :
                ∃ $[$exBinders]*, $disj := by $(← seqOf (← slotWitnessTactic mod step none))))
              conj := conj.push h
            for x in idents do vals := vals.insert x.getId x
            t := t + 1
            u := u + 1
            vals := vals.insert (Name.mkSimple s!"st{u}") b
          if let some k := k then boundTerms := boundTerms.push (k, S)
        -- A segment with no slot leaves `cur`: `st{i}` was substituted by it.
        if S != 0 then cur := next
      if line.isSegment then j := j + 1
    | .anyActionOrStutter _ => throwError "bug: an unrolled line in a trace spec: {line}"
  if let some m := bound? then
    let some (k₀, S₀) := boundTerms[0]? | throwError "bug: a bound on the steps without segments"
    let sum ← boundTerms[1:].toArray.foldlM (init := ← `($(mkIdent `Veil.TraceReachability.slotSteps) $k₀ $(quote S₀)))
      fun acc (k, S) => `($acc + $(mkIdent `Veil.TraceReachability.slotSteps) $k $(quote S))
    let rws ← boundTerms.mapM fun (k, S) =>
      `(Lean.Parser.Tactic.rwRule| $(mkIdent `Veil.TraceReachability.slotSteps_eq):ident (k := $k) (S := $(quote S)) (by omega))
    conj := conj.push (← `(by show $sum ≤ $(quote m); rw [$rws,*]; omega))
  -- The arguments of the unrolled theorem, by the names of its binders.
  let mut args : Array Term := #[]
  for n in forallBinderNames unrolled do
    if let some v := vals[n]? then args := args.push v
    else if introNames.contains n || n == actionTagTypeName || n == actionTagEnumInstName then
      args := args.push (mkIdent n)
    else throwError "bug: no value for the binder {n} of the unrolled trace query"
  let hU := mkIdent `hU
  let mut script : Array (TSyntax `tactic) := #[]
  let introIdents := introNames.map mkIdent
  script := script.push (← `(tactic| intro $[$introIdents]* $hc:ident))
  script := script.push (← obtainTuple ((Array.range ci).map c) hc)
  script := script ++ (← sortLets mod ct?)
  if !mod.actions.isEmpty then
    let tagType := mkIdent (mod.name ++ Name.toEnumConcreteTypeName actionTagTypeName)
    script := script.push (← `(tactic| let $actionTagType : Type := $tagType))
    script := script.push (← `(tactic|
      let $(mkIdent actionTagEnumInstName) : $(Ident.toEnumClass actionTagType) $actionTagType := inferInstance))
  script := script.push (← `(tactic| have $hU := $(← Term.exprToSyntax proof)))
  script := script ++ tacs
  script := script.push (← `(tactic| exact @$hU $args* $(← anonymousTuple conj)))
  let mv ← mkFreshExprMVar clean
  -- Without recovery: a step that fails must fail the proof, not be admitted with `sorry`.
  let goals ← Term.withoutErrToSorry <| Tactic.run mv.mvarId! <| Tactic.withoutRecover do
    for tac in script do Tactic.evalTactic tac
  unless goals.isEmpty do throwError "bug: the proof of a reachability statement left goals"
  instantiateMVars mv

/-- Prove `clean`, the reachability statement `∃ …, chain` of `spec` with segment `j` taking
`counts[j]` steps, from `proof` of `unrolled`, the same trace unrolled without stutters. -/
def proveReachExists (mod : Module) (spec : TraceSpec) (counts : Array Nat) (clean unrolled proof : Expr) :
    TermElabM Expr := do
  let numActions := mod.actions.size
  let d (i : Nat) : Ident := mkIdent (Name.mkSimple s!"d{i}")
  -- A step of the unrolled trace by any action, as `sys.next th a b`.
  let nextOf (h : Ident) : TermElabM Term := do
    if numActions == 1 then return ← `(⟨_, ($h).2⟩)
    let x := mkIdent `x
    let alts ← (Array.range numActions).mapM fun _ => `(rcasesPat| $x:ident)
    let med ← `(Lean.Parser.Tactic.rcasesPatMed| $[$alts]|*)
    let lo ← `(Lean.Parser.Tactic.rcasesPatLo| $med:rcasesPatMed)
    `(by rcases $h:ident with $lo <;> exact ⟨_, ($x).2⟩)
  let path (hs : Array Term) : TermElabM Term := do
    let refl ← `($(mkIdent ``RelationalTransitionSystem.stepsIn.refl) _)
    hs.foldrM (init := refl) fun h acc => `($(mkIdent ``RelationalTransitionSystem.stepsIn.step) _ _ _ _ $h $acc)
  let leading := spec.head?.any (·.isSegment)
  let mut di := 1
  let mut u := 0
  let mut conj : Array Term := #[]
  let mut states : Array Term := #[]
  if !leading then
    conj := conj.push (d 0)
    states := states.push (stIdent 0)
  let mut j := 0
  for line in spec do
    match line with
    | .assertion _ =>
      conj := conj.push (d di)
      di := di + 1
    | .action a =>
      let some act := mod.actions.find? (·.name == a) | throwError "bug: unknown action {a}"
      let (_, params) ← mod.declarationAllParams act.name act.declarationKind
      let holes ← params.mapM fun _ => `(_)
      conj := conj.push (← anonymousTuple (holes.push (← `(($(d di)).2))))
      di := di + 1
      u := u + 1
      states := states.push (stIdent u)
    | .anyAction =>
      conj := conj.push (← nextOf (d di))
      di := di + 1
      u := u + 1
      states := states.push (stIdent u)
    | .anyNActions _ | .anyActions | .anyNOrFewerActions _ =>
      let n := match line with | .anyNActions n => n | _ => counts[j]!
      let nexts ← (Array.range n).mapM fun q => nextOf (d (di + q))
      di := di + n
      u := u + n
      states := states.push (stIdent u)
      if leading && j == 0 && line.isSegment then
        conj := conj.push (← `(($(mkIdent ``RelationalTransitionSystem.reachableIn_iff_stepsIn) _ _ _ _).2
          ⟨$(stIdent 0), ($(d 0)).1, ($(d 0)).2, $(← path nexts)⟩))
      else
        conj := conj.push (← path nexts)
      if line.isSegment then j := j + 1
    | .anyActionOrStutter _ => throwError "bug: an unrolled line in a trace spec: {line}"
  let unrolledNames := existsBinderNames unrolled
  let pats ← (unrolledNames.map mkIdent ++ (Array.range di).map d).mapM fun x => `(Lean.Parser.Tactic.rcasesPatLo| $x:ident)
  let cleanNames := existsBinderNames clean
  let mut witnesses : Array Term := #[]
  let mut si := 0
  for n in cleanNames do
    if isStateName n && si < states.size then
      witnesses := witnesses.push states[si]!
      si := si + 1
    else witnesses := witnesses.push (mkIdent n)
  unless si == states.size do throwError "bug: the existence statement binds {si} of {states.size} states"
  let hU := mkIdent `hU
  let tuple := witnesses ++ conj
  let script : Array (TSyntax `tactic) := #[
    ← `(tactic| have $hU := $(← Term.exprToSyntax proof)),
    ← `(tactic| obtain ⟨$[$pats],*⟩ := $hU),
    ← `(tactic| exact ⟨$[$tuple],*⟩)]
  let mv ← mkFreshExprMVar clean
  -- Without recovery: a step that fails must fail the proof, not be admitted with `sorry`.
  let goals ← Term.withoutErrToSorry <| Tactic.run mv.mvarId! <| Tactic.withoutRecover do
    for tac in script do Tactic.evalTactic tac
  unless goals.isEmpty do throwError "bug: the proof of a reachability statement left goals"
  instantiateMVars mv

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
query covers every length (`RelationalTransitionSystem.stepsIn_padded`); when those slots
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

/-- The error of a failed query for at most `k` steps: the steps are left out for a trace without
segments, whose length is fixed. -/
def queryFailed (spec : TraceSpec) (k : Nat) (reason : MessageData) : MessageData :=
  if spec.any (·.isSegment) then m!"the query for at most {k} steps failed: {reason}" else reason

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
    | .failed reason => throwError (queryFailed spec k reason)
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

/-- " Solver queries: …", for a trace with segments, whose search may ask several; nothing for one
without, which asks once. -/
private def queriesMsg (segments : Bool) (result : TraceSearchResult) : String :=
  if segments then s!" Solver queries: {result.queries}, unsatisfiable: {result.unsatAnswers}." else ""

/-- "Re-check with" and the trace's steps as a `sat trace`, for a trace with segments; nothing for
one without, whose steps the command already spells out. -/
private def recheckMsg (segments : Bool) (recheck : String) : String :=
  if segments then s!"\nRe-check with:\n{recheck}" else ""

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
  let segments := spec.any (·.isSegment)
  let (result, existence?, recheck, (traceJson, traceText)) ← Command.runTermElabM fun _ => do
    let mut result ← searchTrace mod spec caps minimal ct?
    -- The search asks SMT, which gives the traces. The theorem follows `veil.solver`.
    if let some (stmt, proof) := result.minimality then
      let proof ← reproveWithSolver stmt proof m!"no trace has fewer than {result.length} \
        {if result.length == 1 then "step" else "steps"} in {segmentsDesc spec}"
      result := { result with minimality := some (stmt, proof) }
      -- The theorem is stated over reachability (the query that proved it is at one step fewer).
      if name.isSome && segments then
        let m := result.length - 1
        let slots := caps.map (min · m)
        let bound? := if slots.foldl (· + ·) 0 > m then some m else none
        let clean ← mkReachStatementExpr mod spec (.below result.length caps) false ct?
        let proof ← proveReachForall mod spec slots bound? ct? clean stmt proof
        result := { result with minimality := some (clean, proof) }
    -- The existence theorem: the trace found, without its stutters, replayed. The kernel checks
    -- the replay, so the theorem does not depend on the solver.
    let existence? ← name.mapM fun _ => do
      let counts := result.steps.map (·.size)
      let (stmt, _) ← mkTraceStatementExpr mod (unrollTraceSpec spec counts false) true (ct? := ct?)
      let tr ← result.found.withoutStutters
      let mv ← mkFreshExprMVar stmt
      let goals ← Tactic.run mv.mvarId! (replayTrace mod tr mv.mvarId!)
      unless goals.isEmpty do throwError "bug: replaying the trace left goals"
      let proof ← instantiateMVars mv
      unless segments do return (stmt, proof)
      -- The theorem is stated over reachability, and proved from the replayed trace.
      let clean ← mkReachStatementExpr mod spec (.exactly counts) true ct?
      return (clean, ← proveReachExists mod spec counts clean stmt proof)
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
    .{queriesMsg segments result}\n{traceText}{recheckMsg segments recheck}"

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
      unless segments do return Sum.inl (stmt, proof)
      -- The theorem is stated over reachability: every segment within its cap.
      let clean ← mkReachStatementExpr mod spec (.within caps) false ct?
      return Sum.inl (clean, ← proveReachForall mod spec slots none ct? clean stmt proof)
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
    | .failed reason => throwError (queryFailed spec limit reason)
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
    logViolation m!"Counterexample{stepsInSegments spec result.length}{forDesc for?}{shortestMsg}.\
      {queriesMsg segments result}\n{traceText}{recheckMsg segments recheck}"

/-- Run `act` in a task of its own, whose messages and widgets are reported at `stx` when it is done.
The command returns at once, so the next commands are elaborated while `act` runs. -/
private def runInBackground (stx : Syntax) (act : CommandElabM Unit) : CommandElabM Unit := do
  let cancelTk ← IO.CancelToken.new
  let wrapped ← Command.wrapAsyncAsSnapshot (fun () => act) cancelTk
  let task ← (wrapped ()).asTask (prio := .dedicated)
  Command.logSnapshotTask { stx? := some stx, cancelTk? := cancelTk, task }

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
  -- `for th`: the trace is stated for that theory.
  let for? ← forTheory.mapM fun t => do
    let concrete ← Command.runTermElabM fun _ => elabConcreteTheory mod t
    return { concrete, text := (← liftCoreM <| PrettyPrinter.ppTerm t).pretty : TraceFor }
  let segments := parsedSpec.any (·.isSegment)
  if minimal && !segments then
    throwError "`minimal` needs an `any actions` or `any n or fewer actions` line"
  if (segments || for?.isSome) && pf.isSome then
    throwError "a trace with `any actions`, `any n or fewer actions` or `for` proves its own \
      theorems; remove the proof"
  -- Without a proof, Veil asks the solver itself, and proves the theorems of a named trace.
  let some proofTerm := pf | do
    let run : CommandElabM Unit :=
      if isExpectedSat then elabTraceSearch (name.map (·.getId)) minimal parsedSpec for?
      else elabTraceRefute (name.map (·.getId)) parsedSpec for?
    -- A named trace adds theorems that the next commands may use, so it is elaborated here. An
    -- unnamed one only reports, so it is solved in the background while the next commands go on.
    if name.isSome then run else runInBackground stx run
  -- A fixed trace with a proof: the proof proves the query's claim, for `sat` that the trace exists.
  let (assertion, thmName) ← Command.runTermElabM fun _ => do
    let thmName ← match name with | some n => pure n | none => mkIdent <$> mkFreshUserName `trace
    let (assertion, _) ← mkTraceStatement mod (parsedSpec.flatMap expandTraceLine)
      (existential := isExpectedSat)
    return (assertion, thmName)
  -- Not in parallel: proofs that ask the solver for a model (`veil_trace_witness`) need the main
  -- thread (see `Veil/Core/Tools/ModelChecker/Symbolic/TraceWitness.lean`).
  elabCommand (← `(set_option Elab.async false in theorem $thmName : $assertion := $proofTerm))

@[incremental] elab_rules : command
  | `(command| $r:expected_smt_result trace $[[ $name ]]? $[$m:traceMinimal]? $[$f:traceFor]?
      { $spec:traceSpec } $[$pf:term]?) =>
    -- `traceFor` is `" for " term:max`.
    elabTraceSpec r name m.isSome (f.map (⟨·.raw[1]⟩)) spec pf

end Veil
