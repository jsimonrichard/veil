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
lenses, so `M`'s actions run on the composition through them. -/

namespace Veil

open Lean Elab Command Term

syntax (name := genProjections) "#gen_projections" : command

/-- Which templates the projections support, with an error for the rest. -/
private def throwIfProjectionUnsupported (template : Module) (occurrence : ModuleInstance) :
    CommandElabM Unit := do
  unless template.moduleReferences.isEmpty do
    throwErrorAt occurrence.userSyntax
      "projections of isolates whose module references other modules are not supported yet"
  if template.parameters.any (·.kind == .moduleTypeclass .userDefined) then
    throwErrorAt occurrence.userSyntax
      "projections of isolates whose module declares `instantiate` parameters are not supported yet"

def Module.declareProjections (mod : Module) : CommandElabM Unit := do
  if mod.instances.isEmpty then
    throwError "#gen_projections needs a module with isolates"
  if mod.parameters.any (·.kind == .moduleTypeclass .userDefined) then
    throwError "projections of a module that declares `instantiate` parameters are not supported yet"
  let binders ← mod.theoremBinders
  let sorts ← mod.uninterpretedParamIdents
  let compState ← `(term| $(mkIdent stateName) ($(mkIdent fieldAbstractDispatcherName) $sorts*))
  let compTheory ← `(term| $(mkIdent theoryName) $sorts*)
  for occurrence in mod.instances do
    let some template ← getModuleTemplate? occurrence.moduleName
      | throwError "unknown module {occurrence.moduleName} of isolate {occurrence.name}"
    throwIfProjectionUnsupported template occurrence
    let args ← template.occurrenceTypeArguments occurrence
    let m := template.name
    let templateState ← `(term| $(mkIdent (m ++ stateName)) ($(mkIdent (m ++ fieldAbstractDispatcherName)) $args*))
    let templateTheory ← `(term| $(mkIdent (m ++ theoryName)) $args*)
    let field (name : Name) : Ident := mkIdent (isolateMemberName occurrence.name name)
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
    let stateLens := mkIdent (isolateStateLensName occurrence.name)
    let theoryLens := mkIdent (isolateTheoryLensName occurrence.name)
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

@[command_elab genProjections]
def elabGenProjections : CommandElab := fun _ => do
  let mod ← getCurrentModule (errMsg := "#gen_projections is only available inside a Veil module")
  mod.throwIfSpecNotFinalized
  mod.declareProjections

end Veil
