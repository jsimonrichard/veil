module

public import Veil

/-! Symbolic counterexamples retain ordinary module arguments, in declaration
order, across state/theory/label construction. Check the structured counterexample
and the actual reconstructed parameter values, including class dictionaries. -/

set_option veil.smt.trust false
set_option veil.printCounterexamples false

open Lean Elab Command Meta

open Lean Elab Command Meta in
private meta def counterexampleField (record : Json) (name : String) : CommandElabM Json := do
  let .ok fields := (record.getObjValD "fields").getArr? | throwError "missing record fields: {record}"
  let some field := fields.find? (fun field => field.getObjValD "name" == toJson name)
    | throwError "missing field {name}: {record}"
  return field.getObjValD "value"

open Lean Elab Command in
private meta def counterexampleNat (value : Json) : CommandElabM Nat := do
  let .ok value := value.getNat? | throwError "expected a natural number, got {value}"
  return value

open Lean Elab Command in
private meta def counterexampleMapAt (map key : Json) : CommandElabM Json := do
  let .ok entries := (map.getObjValD "entries").getArr? | throwError "missing map entries: {map}"
  let some entry := entries.find? (fun entry => entry.getObjValD "key" == key)
    | throwError "missing map key {key}: {map}"
  return entry.getObjValD "value"

open Lean Meta in
private meta def reconstructedNatJson (value : Expr) : MetaM Json := do
  let ty ← whnf (← inferType value)
  let value ← if ty.isAppOf ``Fin then mkAppM ``Fin.val #[value] else pure value
  let value ← reduce value
  let .lit (.natVal n) := value | throwError "expected reconstructed numeral, got {value}"
  return toJson n

veil module CexLedger

type tenant
param ceiling : Nat
function granted : tenant → Nat
after_init { granted T := 0 }

action issue (t : tenant) {
  require granted t < ceiling
  granted t := granted t + 1
}

action revoke (t : tenant) {
  require 0 < granted t
  granted t := granted t - 1
}

invariant [within_ceiling] ∀ t : tenant, granted t ≤ ceiling
#gen_spec
end CexLedger

veil module CexAccount

type tenant
param ceiling : Nat
param owner : tenant
param ledger : CexLedger tenant ceiling
individual used : Nat
after_init { used := 0 }

action acquire {
  require used < ledger.granted owner
  used := used + 1
}

invariant [grant_backed] used ≤ ledger.granted owner
#gen_spec
end CexAccount

veil module CexComposition

type tenant
param owner : tenant
param other : tenant
isolate ledger : CexLedger (tenant := tenant) (ceiling := 2) external
isolate account : CexAccount (tenant := tenant) (ceiling := 2)
  (owner := owner) (ledger := ledger) with ledger external

assumption [owners_differ] owner ≠ other

safety [no_overdraw] account.used ≤ ledger.granted owner

#gen_spec

#guard_msgs(drop info, drop warning) in
set_option veil.violationIsError false in
#check_invariants

run_cmd do
  let results ← Veil.Verifier.waitEnabledSync
  let mod ← Veil.getCurrentModule
  let nameFor (name : Name) := (mod.instanceNames.find? (·.1 == name)).map (·.2)
  let some revoke := nameFor `ledger.revoke | throwError "missing revoke action"
  let some backed := nameFor `account.grant_backed | throwError "missing account invariant"
  let some granted := nameFor `ledger.granted | throwError "missing granted field"
  let some used := nameFor `account.used | throwError "missing used field"
  let mut sawWP := false
  let mut sawTR := false
  for vc in results.vcs do
    let .induction metadata := vc.metadata
    unless metadata.action == revoke && metadata.property == backed do continue
    unless vc.status == some .disproven do throwError "revocation was not disproven"
    for d in vc.timing.dischargers do
      let some (.disproven (some (.sat models)) _) := d.result | continue
      for model in models do
        let some model := model | throwError "missing structured revocation counterexample"
        let json := model.structuredJson
        let owner := (json.getObjValD "extraVals").getObjValD "owner"
        let other := (json.getObjValD "extraVals").getObjValD "other"
        unless owner != .null && other != .null && owner != other do
          throwError "counterexample lost the distinct module parameter bindings"
        -- Check the reconstructed Instantiation itself, not just raw solver JSON.
        liftTermElabM do
          let cti ← Veil.buildCounterexampleExprs model.raw mod revoke
          for (name, expected) in [(`CexComposition.Instantiation.owner, owner),
              (`CexComposition.Instantiation.other, other)] do
            let value ← mkAppM name #[cti.instExpr]
            let actual ← reconstructedNatJson value
            unless actual == expected do throwError "wrong reconstructed argument {name}: {actual}"
        let pre := json.getObjValD "preState"
        let before ← counterexampleNat (← counterexampleMapAt (← counterexampleField pre granted.toString) owner)
        let usedBefore ← counterexampleNat (← counterexampleField pre used.toString)
        unless 0 < before && usedBefore ≤ before do throwError "invalid revocation pre-state"
        let label := json.getObjValD "label"
        let .ok args := (label.getObjValD "args").getArr? | throwError "missing action arguments"
        unless label.getObjValD "name" == toJson revoke.toString &&
            args.size == 1 && args[0]!.getObjValD "value" == owner do
          throwError "counterexample action lost its owner argument"
        let post := json.getObjValD "postState"
        if post == .null then
          sawWP := true
        else
          sawTR := true
          let after ← counterexampleNat (← counterexampleMapAt (← counterexampleField post granted.toString) owner)
          let usedAfter ← counterexampleNat (← counterexampleField post used.toString)
          unless before == after + 1 && usedAfter == usedBefore && usedAfter > after do
            throwError "counterexample does not exhibit the foreign-step safety violation"
  unless sawWP && sawTR do throwError "expected structured WP and TR counterexamples"
end CexComposition

public class CexDictionary where
  amount : Nat
  deriving Repr

public instance : Inhabited CexDictionary := ⟨⟨99⟩⟩

veil module CexDictionaryParameters

param limit : Nat
type tenant
param owner : tenant
param dictionary : CexDictionary

individual used : Nat
individual holder : tenant

after_init { used := 0; holder := owner }

action spend (t : tenant) {
  require dictionary.amount > limit
  used := dictionary.amount
  holder := t
}

invariant [bounded] used ≤ limit
#gen_spec

#guard_msgs(drop info, drop warning) in
set_option veil.violationIsError false in
#check_invariants

run_cmd do
  let results ← Veil.Verifier.waitEnabledSync
  let mod ← Veil.getCurrentModule
  let mut count := 0
  for vc in results.vcs do
    let .induction metadata := vc.metadata
    unless metadata.action == `spend && metadata.property == `bounded do continue
    for d in vc.timing.dischargers do
      let some (.disproven (some (.sat models)) _) := d.result | continue
      for model in models do
        let some model := model | throwError "missing structured dictionary counterexample"
        count := count + 1
        let json := model.structuredJson
        let extra := json.getObjValD "extraVals"
        let amount := if extra.getObjValD "dictionary" != .null then
          extra.getObjValD "dictionary" else extra.getObjValD "dictionary.amount"
        let limit ← counterexampleNat (extra.getObjValD "limit")
        unless (← counterexampleNat amount) > limit do throwError "lost the dictionary guard"
        liftTermElabM do
          let cti ← Veil.buildCounterexampleExprs model.raw mod `spend
          let dictionary ← mkAppM `CexDictionaryParameters.Instantiation.dictionary #[cti.instExpr]
          let field ← mkAppOptM ``CexDictionary.amount #[some dictionary]
          let actual ← reconstructedNatJson field
          unless actual == amount do throwError "dictionary was replaced by a default: {actual}"
          let limitExpr ← mkAppM `CexDictionaryParameters.Instantiation.limit #[cti.instExpr]
          let actualLimit ← reconstructedNatJson limitExpr
          unless actualLimit == toJson limit do throwError "wrong interleaved value parameter"
        let post := json.getObjValD "postState"
        if post != .null then
          unless (← counterexampleField post "used") == amount do
            throwError "post-state does not preserve the model dictionary value"
  unless count ≥ 2 do throwError "expected WP and TR dictionary counterexamples"

-- The rendered trace does not show module value parameters (the structured check
-- below does), and a named trace (which would replay the model, dictionary
-- included) does not support them yet: "unexpected binder limit : Nat in a trace
-- statement".
/--
info: Found a trace.
  Instantiation:
    tenant = Fin 1
  State 0 (via init):
    used = 0
    holder = 0
  State 1 (via spend(t=0)):
    used = 1
    holder = 0
-/
#guard_msgs in
sat trace {
  spend
  assert (used > limit)
}

-- The trace read from the solver's model keeps the model's module arguments: its
-- theory type takes the model's `limit` and `dictionary`, not a resynthesized
-- instance, and the step's update reads the same dictionary.
open Lean Elab Command Meta Term Veil in
run_cmd liftTermElabM do
  let mod ← Veil.getCurrentModule
  let spec : Veil.TraceSpec := [.action `spend, .assertion (← `(term| ($(mkIdent `used) > $(mkIdent `limit))))]
  let (_, _, answer) ← Veil.askTraceBound mod spec (Veil.segmentCaps spec 1) 1
  let .sat tr := answer | throwError "expected a trace"
  let args := tr.theoryType.getAppArgs
  unless args.size == 4 do throwError "expected four module arguments, got {args}"
  let limit ← reconstructedNatJson args[0]!
  let amount ← reconstructedNatJson (← mkAppOptM ``CexDictionary.amount #[some args[3]!])
  let some st := tr.stateExprs[1]? | throwError "expected two states"
  let used ← reconstructedNatJson (← mkAppM `CexDictionaryParameters.State.used #[st])
  unless amount.getNat?.toOption.get! > limit.getNat?.toOption.get! do
    throwError "trace lost its value parameters: amount {amount}, limit {limit}"
  unless used == amount do
    throwError "trace resynthesized its dictionary: used {used}, amount {amount}"

end CexDictionaryParameters
