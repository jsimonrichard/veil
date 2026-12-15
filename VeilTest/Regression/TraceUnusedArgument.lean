module

public import Veil

/-!
The solver's model gives no value for an action argument that the query does not mention, such
as one the action never reads: lean-smt declares only the variables its query mentions. Any value
of such an argument satisfies the query, so the trace shows the argument's default value rather
than failing to read the model. A transition's tag is always in the query, and a model without
one is reported as an error instead (see `buildTraceFromModel`).
-/

veil module TraceUnusedArgument

type node
relation seen : node → Bool
individual flag : Bool

#gen_state

after_init {
  seen N := false
  flag := false
}

action raise (_n : node) {
  flag := true
}

action mark (n : node) {
  seen n := true
}

#guard_msgs(drop warning) in
#gen_spec

/--
info: ✅ Satisfying trace found
  Instantiation:
    node = Fin 1
  State 0 (via init):
    seen = {}
    flag = false
  State 1 (via raise(_n=0)):
    seen = {}
    flag = true
-/
#guard_msgs in
sat trace {
  raise
  assert flag
}

/--
info: Found a trace with 1 step in `any actions`. Solver queries: 1, unsatisfiable: 0.
  Instantiation:
    node = Fin 1
  State 0 (via init):
    seen = {}
    flag = false
  State 1 (via raise(_n=0)):
    seen = {}
    flag = true
Re-check with:
sat trace {
  raise
  assert flag
}
-/
#guard_msgs in
sat trace {
  any actions
  assert flag
}

end TraceUnusedArgument
