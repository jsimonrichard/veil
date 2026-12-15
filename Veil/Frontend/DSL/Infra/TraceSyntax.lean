module

public meta import Lean

public meta section

namespace Veil

declare_syntax_cat expected_smt_result
scoped syntax (name := expected_sat) "sat" : expected_smt_result
scoped syntax (name := expected_unsat) "unsat" : expected_smt_result

declare_syntax_cat trace_line
scoped syntax (name := any_action_star) "*" : trace_line
scoped syntax (name := any_action) atomic("any" "action") : trace_line
syntax traceAnyAction := any_action_star <|> any_action

scoped syntax (name := traceAnyNActions) "any " num " actions": trace_line
/-- Some number of steps, each by any action, up to `veil.trace.maxSteps`. The solver picks the
length. -/
scoped syntax (name := traceAnyActions) atomic("any" "actions") : trace_line
/-- At most `n` steps, each by any action. The solver picks the length. `or` and `fewer` are not
reserved, so they stay usable as identifiers. -/
scoped syntax (name := traceAnyNOrFewerActions) atomic("any " num &" or" &" fewer" " actions") :
  trace_line

scoped syntax (name := traceActionName) ident : trace_line
-- `any actions` and `any n or fewer actions` before `any n actions`, which would consume `any n`.
syntax traceAction := (traceActionName <|> traceAnyAction <|> traceAnyActions <|>
  traceAnyNOrFewerActions <|> traceAnyNActions)

scoped syntax (name := traceAssertion) "assert " term:max : trace_line

syntax traceLine := (traceAction <|> traceAssertion)
syntax traceSpec := manyIndent(traceLine)

/-- `minimal` after a trace's name: also prove that no shorter trace exists. -/
syntax traceMinimal := &"minimal"

scoped syntax expected_smt_result "trace" ("[" ident "]")? (traceMinimal)? "{"
  traceSpec
"}" (term)? : command

end Veil
