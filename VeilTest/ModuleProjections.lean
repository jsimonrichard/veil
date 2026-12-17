module

public import Veil

/-! # Projections of a composition onto its isolates

`#gen_projections` declares, for each isolate, the lenses that view the
composition's state and theory as the isolate's module's own. -/

veil module ProjCounter
type node
param limit : Nat
immutable individual owner : node
individual value : Nat
relation seen (n : node)
after_init { value := 0; seen N := False }
action increment (n : node) {
  require value < limit
  value := value + 1
  seen n := True
}
invariant [bounded] value ≤ limit
#gen_spec
end ProjCounter

veil module ProjPair
type node
isolate a : ProjCounter (node := node) (limit := 3)
isolate b : ProjCounter (node := node) (limit := 5)
action step (n : node) {
  require a.value < 3
  a.increment n
}
invariant [trivial] True
#gen_spec
#gen_projections
end ProjPair

open Veil

section
variable (node : Type) [DecidableEq node] [Inhabited node]

/-! Each isolate's lens reads and writes only its own fields, at its own
bindings (`limit` is 3 for `a` and 5 for `b`). -/
example (s : ProjPair.State (ProjPair.FieldAbstractType node)) :
    (ProjPair.a.stateLens node).getFrom s =
      (⟨s.inst_1_a__field__value, s.inst_1_a__field__seen⟩ :
        ProjCounter.State (ProjCounter.FieldAbstractType node 3)) := rfl

example (c : ProjCounter.State (ProjCounter.FieldAbstractType node 5))
    (s : ProjPair.State (ProjPair.FieldAbstractType node)) :
    (ProjPair.b.stateLens node).setIn c s =
      { s with inst_1_b__field__value := c.value, inst_1_b__field__seen := c.seen } := rfl

example (s : ProjPair.State (ProjPair.FieldAbstractType node)) (c) :
    (ProjPair.a.stateLens node).getFrom ((ProjPair.b.stateLens node).setIn c s) =
      (ProjPair.a.stateLens node).getFrom s := rfl

example (t : ProjPair.Theory node) :
    ((ProjPair.b.theoryLens node).readFrom t : ProjCounter.Theory node 5).owner =
      t.inst_1_b__field__owner := rfl
end

/-! Unsupported compositions are errors. -/
veil module ProjNoIsolates
individual x : Nat
after_init { x := 0 }
action bump { x := x + 1 }
invariant [trivial] True
#gen_spec
/-- error: #gen_projections needs a module with isolates -/
#guard_msgs in
#gen_projections
end ProjNoIsolates

veil module ProjSource
type tx
relation finalized (t : tx)
after_init { finalized T := False }
action finalize (t : tx) { finalized t := True }
invariant [trivial] True
#gen_spec
end ProjSource

/-! For the initializer and each action, `#gen_projections` proves by `rfl`
that the composition's procedure has the weakest precondition of the module's
action through the lenses (`_wp_eq`), and that the action through the lenses
is the action on the isolate's own state (`_wp_lift`, `_ext_wp_lift`). -/
/-- info: 'ProjPair.b.increment_wp_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ProjPair.b.increment_wp_eq

#guard_msgs(drop info) in
#check @ProjPair.a.initializer_wp_eq
#guard_msgs(drop info) in
#check @ProjPair.a.initializer_wp_lift
#guard_msgs(drop info) in
#check @ProjPair.b.increment_wp_lift
#guard_msgs(drop info) in
#check @ProjPair.b.increment_ext_wp_lift

/-! Isolates of different modules get lenses onto their own modules. -/
veil module ProjMixed
type node
isolate counter : ProjCounter (node := node) (limit := 2)
isolate log : ProjSource (tx := node)
action record (n : node) {
  require counter.value < 2
  counter.increment n
  log.finalize n
}
invariant [trivial] True
#gen_spec
#gen_projections
end ProjMixed

example (node : Type) [DecidableEq node] [Inhabited node]
    (s : ProjMixed.State (ProjMixed.FieldAbstractType node)) :
    ((ProjMixed.log.stateLens node).getFrom s : ProjSource.State (ProjSource.FieldAbstractType node)).finalized =
      s.inst_3_log__field__finalized := rfl

#guard_msgs(drop info) in
#check @ProjMixed.log.finalize_wp_eq

veil module ProjReader
type tx
param source : ProjSource tx
relation seen (t : tx)
after_init { seen T := False }
action observe (t : tx) {
  require source.finalized t
  seen t := True
}
invariant [trivial] True
#gen_spec
end ProjReader

veil module ProjWithReference
type tx
isolate source : ProjSource (tx := tx)
isolate reader : ProjReader (tx := tx) (source := source) with source
action finalize (t : tx) { source.finalize t }
invariant [trivial] True
#gen_spec
/-- error: projections of isolates whose module references other modules are not supported yet -/
#guard_msgs in
#gen_projections
end ProjWithReference
