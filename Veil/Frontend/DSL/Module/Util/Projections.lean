module

public meta import Veil.Frontend.DSL.Module.Util.Isolate
public meta import Veil.Frontend.DSL.Module.Util.StateTheory
public import Veil.Frontend.DSL.State.SubState

public meta section

/-! # Projections of a composition onto its isolates

`#gen_projections`, after `#gen_spec` in a module with isolates, declares for
each isolate `a : M` the lenses that view the composition as `M`, at the
abstract field representation:

- `a.stateLens : IsSubStateOf (M.State (M.FieldAbstractType …)) (State (FieldAbstractType …))`
  reads and writes the fields `M` gives `a`;
- `a.theoryLens : IsSubReaderOf (M.Theory …) (Theory …)` reads its immutable
  fields.

`M`'s arguments are those `a` binds. Veil's actions are generic over such
lenses, so `M`'s actions run on the composition through them.

It also proves, for the initializer and each action `act` of `M`, by `rfl`:

- `a.act_wp_eq`: the composition's procedure for `act` has the weakest
  precondition of `M.act` run through `a`'s lenses;
- `a.act_wp_lift` (and `a.act_ext_wp_lift`, for the external form that `M`'s
  transitions use): `M.act` run through the lenses has the weakest
  precondition of `M.act` on `a`'s own state, with the post-state written
  back through the lens.

Both are stated for a constant failure handler, the form transitions are
derived from: exception ids are numbered per module, so the composition's
procedure reports different ids from `M.act`. -/

namespace Veil

open Lean Elab Command Term
open Lean.Parser.Term (bracketedBinder namedArgument)

syntax (name := genProjections) "#gen_projections" : command

/-- `M`'s sort and parameter arguments as `occurrence` binds them, in `M`'s
parameter order: the arguments of `M.State`, `M.Theory` and `M.Label` for that
occurrence. -/
def Module.occurrenceTypeArguments (template : Module) (occurrence : ModuleInstance) :
    CommandElabM (Array Term) :=
  template.parameters.filterMapM fun p => do
    match p.kind with
    | .sort _ | .userParameter =>
      let some (_, value) := occurrence.bindings.find? (·.1 == p.name)
        | throwError "isolate {occurrence.name} does not bind parameter {p.name} of {template.name}"
      return some value
    | _ => return none

/-- Which templates the projections support, with an error for the rest. -/
private def throwIfProjectionUnsupported (template : Module) (occurrence : ModuleInstance) :
    CommandElabM Unit := do
  unless template.moduleReferences.isEmpty do
    throwErrorAt occurrence.userSyntax
      "projections of isolates whose module references other modules are not supported yet"
  if template.parameters.any (·.kind == .moduleTypeclass .userDefined) then
    throwErrorAt occurrence.userSyntax
      "projections of isolates whose module declares `instantiate` parameters are not supported yet"

/-- `explicitBinders`, as an action declares its parameters, as binders of a
theorem. -/
private def explicitToBracketed (binders : Syntax) :
    CommandElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  if binders.isNone then return #[]
  let binders := binders[0]
  let groups := if binders[0].isOfKind ``Lean.unbracketedExplicitBinders then #[binders[0]]
    else binders[0].getArgs
  groups.flatMapM fun group => do
    let (idents, type?) :=
      if group.isOfKind ``Lean.bracketedExplicitBinders then (group[1].getArgs, some group[3])
      else (group[0].getArgs, if group[1].isNone then none else some group[1][1])
    let some ty := type?
      | throwErrorAt group "projections need action parameters with types"
    let idents : Array Ident := idents.map (⟨·[0]⟩)
    return #[← `(bracketedBinder| ($idents* : $(⟨ty⟩)))]

/-- The weakest-precondition arguments that run a declaration of module
`owner` (named `ownerName`) on the composition's state `stt` and theory
`thy`, through lenses `σSub` and `ρSub`. -/
private def wpArguments (owner : Module) (ownerArgs : Array Term) (thy stt : Term)
    (σSub ρSub : Term) : CommandElabM (Array (TSyntax ``Lean.Parser.Term.namedArgument)) := do
  let n := owner.name
  let params := owner.parameters.filter fun p => match p.kind with
    | .sort _ | .userParameter => true | _ => false
  let sortArgs ← (params.zip ownerArgs).mapM fun (p, arg) =>
    `(Lean.Parser.Term.namedArgument| ($(mkIdent p.name) := $arg))
  return #[← `(Lean.Parser.Term.namedArgument| (ρ := $thy)),
    ← `(Lean.Parser.Term.namedArgument| (σ := $stt))] ++ sortArgs ++ #[
    ← `(Lean.Parser.Term.namedArgument| (χ := $(mkIdent (n ++ fieldAbstractDispatcherName)) $ownerArgs*)),
    ← `(Lean.Parser.Term.namedArgument| (χ_rep := $(mkIdent (n ++ `instAbstractFieldRepresentation)) $ownerArgs*)),
    ← `(Lean.Parser.Term.namedArgument| (χ_rep_lawful := $(mkIdent (n ++ `instLawfulAbstractFieldRepresentation)) $ownerArgs*)),
    ← `(Lean.Parser.Term.namedArgument| (σ_sub := $σSub)),
    ← `(Lean.Parser.Term.namedArgument| (ρ_sub := $ρSub))]

def Module.declareProjections (mod : Module) : CommandElabM Unit := do
  if mod.instances.isEmpty then
    throwError "#gen_projections needs a module with isolates"
  if mod.parameters.any (·.kind == .moduleTypeclass .userDefined) then
    throwError "projections of a module that declares `instantiate` parameters are not supported yet"
  let binders ← mod.uninterpretedParamBinders
  let sortClassBinders ← (mod.parameters.filter fun p =>
    p.kind == .moduleTypeclass .sortAssumption).mapM (·.binder)
  let binders := binders ++ sortClassBinders
  let sorts ← mod.uninterpretedParamIdents
  let compState ← `(term| $(mkIdent stateName) ($(mkIdent fieldAbstractDispatcherName) $sorts*))
  let compTheory ← `(term| $(mkIdent theoryName) $sorts*)
  for occurrence in mod.instances do
    let some template ← getModuleTemplate? occurrence.moduleName | unreachable!
    throwIfProjectionUnsupported template occurrence
    let args ← template.occurrenceTypeArguments occurrence
    let m := template.name
    let templateState ← `(term| $(mkIdent (m ++ stateName)) ($(mkIdent (m ++ fieldAbstractDispatcherName)) $args*))
    let templateTheory ← `(term| $(mkIdent (m ++ theoryName)) $args*)
    let field (name : Name) : Ident := mkIdent (occurrenceFieldName occurrence.name name)
    let s := mkIdent `s
    let c := mkIdent `c
    let t := mkIdent `t
    let mutableFields := template.mutableComponents.map (·.name)
    let immutableFields := template.immutableComponents.map (·.name)
    let getFields ← mutableFields.mapM fun f =>
      `(Lean.Parser.Term.structInstField| $(mkIdent f):ident := $s.$(field f):ident)
    let setFields ← mutableFields.mapM fun f =>
      `(Lean.Parser.Term.structInstField| $(field f):ident := $c.$(mkIdent f):ident)
    let readFields ← immutableFields.mapM fun f =>
      `(Lean.Parser.Term.structInstField| $(mkIdent f):ident := $t.$(field f):ident)
    let stateLens := mkIdent (occurrence.name ++ `stateLens)
    let theoryLens := mkIdent (occurrence.name ++ `theoryLens)
    elabVeilCommand (← `(command|
      @[instance_reducible] def $stateLens:ident $binders* : IsSubStateOf $templateState $compState where
        getFrom := fun $s => { $[$getFields:structInstField],* }
        setIn := fun $c $s => { $s with $[$setFields:structInstField],* }
        setIn_getFrom_idempotent := by intro s; cases s; rfl
        setIn_setIn_last := by intro _ _ s; cases s; rfl
        getFrom_setIn_idempotent := by intro c s; cases c; cases s; rfl))
    elabVeilCommand (← `(command|
      @[instance_reducible] def $theoryLens:ident $binders* : IsSubReaderOf $templateTheory $compTheory where
        readFrom := fun $t => { $[$readFields:structInstField],* }))
    -- Correspondence and lifting.
    let stateLensApp ← `(term| $stateLens:ident $sorts*)
    let theoryLensApp ← `(term| $theoryLens:ident $sorts*)
    let refl ← `(term| $(mkIdent ``instIsSubStateOfRefl))
    let reflReader ← `(term| $(mkIdent ``instIsSubReaderOfRefl))
    let compArgs : Array Term := sorts.map (⟨·⟩)
    let onComposition ← wpArguments mod compArgs compTheory compState refl reflReader
    let throughLens ← wpArguments template args compTheory compState stateLensApp theoryLensApp
    let onTemplate ← wpArguments template args templateTheory templateState refl reflReader
    let named (args : Array (TSyntax ``namedArgument)) : Array Term := args.map (⟨·.raw⟩)
    let mut targets : Array (Name × Name × Array (TSyntax ``Lean.Parser.Term.bracketedBinder) × Array Ident × Bool) :=
      #[(`initializer, .mkSimple s!"inst_{occurrence.name.toString.length}_{occurrence.name}__initializer",
        #[], #[], false)]
    for act in ← mod.occurrenceActions occurrence.name do
      targets := targets.push (act.name, act.callee, ← explicitToBracketed act.command[2], act.parameters, true)
    for (name, callee, actionBinders, parameters, isAction) in targets do
      let hp := mkIdent `hp
      let post := mkIdent `post
      let th := mkIdent `th
      let st := mkIdent `st
      let actionArgs : Array Term := parameters.map (⟨·⟩)
      let calleeWp := mkIdent (callee ++ `wp)
      let templateWp := mkIdent (m ++ name ++ `wp)
      let eqName := mkIdent (occurrence.name ++ name.appendAfter "_wp_eq")
      let handler ← `(term| fun _ => $hp)
      let wpTail : Array Term := actionArgs ++ #[handler, post, th, st]
      let lhs := Syntax.mkApp calleeWp (named onComposition ++ wpTail)
      let rhs := Syntax.mkApp templateWp (named throughLens ++ wpTail)
      elabVeilCommand (← `(command|
        open Classical in
        theorem $eqName:ident $binders* $actionBinders* ($hp : Prop)
            ($post : PUnit → $compTheory → $compState → Prop) ($th : $compTheory) ($st : $compState) :
            $lhs = $rhs := by
          rfl))
      let mut lifts := #[(templateWp, name.appendAfter "_wp_lift")]
      if isAction then
        lifts := lifts.push (mkIdent (m ++ name ++ `ext ++ `wp), name.appendAfter "_ext_wp_lift")
      for (wp, liftName) in lifts do
        let liftName := mkIdent (occurrence.name ++ liftName)
        let liftLhs := Syntax.mkApp wp (named throughLens ++ wpTail)
        let smallPost ← `(term| fun r _ small => $post r $th (($stateLensApp).setIn small $st))
        let smallTh ← `(term| ($theoryLensApp).readFrom $th)
        let smallSt ← `(term| ($stateLensApp).getFrom $st)
        let liftRhs := Syntax.mkApp wp (named onTemplate ++ actionArgs ++ #[handler, smallPost, smallTh, smallSt])
        elabVeilCommand (← `(command|
          open Classical in
          theorem $liftName:ident $binders* $actionBinders* ($hp : Prop)
              ($post : PUnit → $compTheory → $compState → Prop) ($th : $compTheory) ($st : $compState) :
              $liftLhs = $liftRhs := by
            rfl))

@[command_elab genProjections]
def elabGenProjections : CommandElab := fun _ => do
  let mod ← getCurrentModule (errMsg := "#gen_projections is only available inside a Veil module")
  mod.throwIfSpecNotFinalized
  mod.declareProjections

end Veil
