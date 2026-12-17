module

public import Veil

/-! # The actions of an isolate, specialized to the occurrence

`Module.occurrenceActions` gives commands that build a composition's actions
from its isolates' actions: each action of an isolate's module, specialized to
one occurrence: the occurrence's state and parameters, and the module's
parameter names. -/

veil module OccurrenceToggle
param limit : Nat
individual value : Nat
after_init { value := 0 }
action add (value' : Bool) {
  require value + 2 ≤ limit
  if value' then
    value := value + 2
  else
    value := value + 1
}
procedure helper { value := value }
action clear_if (x y : Bool) (z : Bool) {
  if x && y && z then
    value := 0
}
action reset { value := 0 }
invariant [bounded] value ≤ limit + 2
#gen_spec
end OccurrenceToggle

veil module OccurrencePair
isolate a : OccurrenceToggle (limit := 4)
isolate b : OccurrenceToggle (limit := 5) external

open Lean Elab Command in
run_cmd do
  let mod ← Veil.getCurrentModule
  for (occurrence, limit) in [(`a, "4"), (`b, "5")] do
    let found ← mod.occurrenceActions occurrence
    -- Procedures are not actions.
    unless found.map (·.name) == #[`add, `clear_if, `reset] do
      throwError "unexpected actions {found.map (·.name)}"
    let add := found[0]!
    let prefix_ := s!"inst_1_{occurrence}__"
    unless add.callee == .mkSimple (prefix_ ++ "procedure__add") do
      throwError "unexpected callee {add.callee}"
    -- The parameter keeps its name, even where it shadows a primed field.
    unless add.parameters.map (·.getId) == #[`value'] do
      throwError "unexpected parameters {add.parameters}"
    -- Parameters in several groups keep their groups and their (fully qualified) types.
    let clear_if := found[1]!
    unless clear_if.parameters.map (·.getId) == #[`x, `y, `z] do
      throwError "unexpected parameters {clear_if.parameters}"
    let groups ← Veil.actionBinderGroups clear_if.binders
    let shown : Array (Array Name × Option String) := groups.map fun (ids, ty) =>
      (ids.map (·.getId), ty.map fun t => (toString t.raw.prettyPrint).trimAscii.toString)
    unless shown == #[(#[`x, `y], some "_root_.Bool"), (#[`z], some "_root_.Bool")] do
      throwError "unexpected parameter groups of clear_if: {repr shown}"
    let text := toString add.command.prettyPrint
    for expected in [prefix_ ++ "field__value", "value'", limit] do
      unless (text.splitOn expected).length > 1 do
        throwError "{expected} missing from the specialized action: {text}"
  -- An unknown occurrence is an error.
  try
    discard <| mod.occurrenceActions `c
    throwError "occurrenceActions accepted an unknown isolate"
  catch e =>
    unless (← e.toMessageData.toString) == "unknown isolate c" do throw e

invariant [trivial] True
#gen_spec
end OccurrencePair
