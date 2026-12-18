module

public import Veil

/-!
A satisfiable trace query whose trace cannot be read from the solver's model is
an error that carries the reason. It used to be reported as a trace found, with
the reason printed only to stderr.
-/

veil module TraceDecodeFailure

individual flag : Bool

#gen_state

after_init {
  flag := false
}

action set_flag {
  flag := true;
}

#guard_msgs(drop warning) in
#gen_spec

#eval Veil.traceDecodeFailureForTesting.set true

/--
error: the solver found a trace, but it could not be read from the model: injected failure (traceDecodeFailureForTesting)
-/
#guard_msgs in
sat trace {
  set_flag
  assert flag
}

/--
error: the solver found a trace, but it could not be read from the model: injected failure (traceDecodeFailureForTesting)
-/
#guard_msgs in
unsat trace {
  set_flag
  assert flag
}

#eval Veil.traceDecodeFailureForTesting.set false

end TraceDecodeFailure
