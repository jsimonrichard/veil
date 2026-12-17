# Veil DSL Reference

A Veil module specifies a **state transition system**, describing:

- the type of the background theory the system assumes
- the type of the state the system operates on

Every Veil module follows a canonical structure with the following components:

1. Module declaration
2. Type declarations
3. Type class instance declarations
4. State and theory components (individuals, relations, functions)
    - the state consists of the mutable components
    - the background theory consists of the `immutable` components
5. State generation via `#gen_state`
6. Ghost relations (to aid specification)
7. Initial state
8. Procedures, actions, and transitions
    - procedures are internal helper routines that can be called from actions
    - actions are externally visible transitions that the environment can invoke
    - transitions are two-state relations; an alternative, relational way of
      specifying what actions specify imperatively
9. Properties (safety, invariants, assumptions, temporal properties)
10. Specification generation & verification commands

### 1. Module Declaration

A Veil module begins with `veil module <Name>` and ends with `end <Name>`:

```lean
module

public import Veil

veil module Ring
-- module contents go here
end Ring
```

The `module` header enables Lean’s module system and must precede the imports.
The `public import Veil` statement brings in all Veil DSL syntax and utilities. It must be public
because a model exports generated declarations whose types and bodies refer to Veil definitions.
Verification tools are imported for elaboration only; compiled model checkers link the runtime dependencies.
`veil module` sets the visibility and transparency of its declarations automatically;
users do not need a `public section` or `@[expose]` annotation.

Reusable module definitions can be instantiated with `isolate`, binding their
parameters and existing component references. See the [modularity guide](Modularity-Guide.md)
for the complete syntax, checked contracts, proof views, and composed bridge example.

### 2. Type Declarations

Veil supports several kinds of type declarations:

#### Uninterpreted Types

Abstract types with no internal structure:

```lean
type node
type round
type value
```

When _verifying_ a module, Veil universally quantifies over its type
parameters, i.e. it checks that the system is correct for **all** types that
satisfy the stated assumptions. When _model checking_, you provide a concrete
instantiation for each of them (e.g. `node := Fin 4`).

#### Parameters

`type` is a special case of the more general `param` command, which declares a
parameter of arbitrary type (`type node` is equivalent to `param node : Type`
plus auto-generated `DecidableEq` and `Inhabited` instances):

```lean
param n : Nat
param m : Fin n   -- dependent parameters are allowed
```

#### Enumerated Types

Types with a finite set of constructors:

```lean
enum color = {red, blue, green}
enum pc_state = {idle, waiting, critical}
```

#### Lean Structures

For complex data types, use the `@[veil_decl]` attribute:

```lean
@[veil_decl] structure Message (node : Type) where
  payload : node
  src : node
  dst : node
```

This marks the structure for use within Veil's verification framework.

### 3. Type Class Instantiation

Veil provides standard type classes for common structures.
Use `instantiate` to introduce them:

```lean
instantiate tot : TotalOrder node
instantiate btwn : Between node
open Between TotalOrder
```

The `open` command makes the type class fields available without qualification.

See `Std.lean` for the complete list of type classes.

### 4. State and Theory Components

State components define the **signature** of your transition system.
There are three kinds:

#### Individuals

Single values of a given type:

```lean
individual leader : List node           -- mutable (default)
immutable individual maxRound : round   -- immutable/constant
```

#### Relations

Predicates over types:

```lean
relation leader : node -> Bool
relation pending : node -> node -> Bool
relation sent (n : node) : Bool
```

Declare relations as `Bool`-valued (rather than `Prop`-valued): this keeps the
state executable, which is what allows the explicit-state model checker to run
your specification.

#### Functions

Total functions from domain to codomain:

```lean
function currentRound : node -> Nat
immutable function nextNode : node -> node
```

#### Hybrid Field Representations

For mutable relations and functions, a domain without `Enumeration` selects a
hybrid representation under the default configuration. It has two cases:

- **Concrete:** stores a finite set or map. The generated default field uses this
  case with an empty container: relations return `false` for every input, and
  functions return the codomain's `default` value (from `Inhabited`) for every
  input. After updates, inputs without a stored entry still return that fallback
  value. Updates with a finite footprint keep the field concrete. For example, with
  `function f : Nat → Nat`, a point update `f 0 := 1` stays concrete. Quantified
  updates can also stay concrete when Veil can enumerate their finite update
  footprint.
- **Canonical:** stores the field as a function. An update without a finite
  footprint switches a concrete field to this case. For example, `f I := I + 1`
  assigns every `Nat` input and has no finite footprint because `Nat` has no
  `Enumeration`. Once canonical, the field remains canonical through subsequent
  updates, including point updates; there is no automatic conversion back.

The **canonical case** has default placeholder `Hashable` and `BEq` instances
(constant hash and always-true equality), which can cause model checking to
merge distinct states and miss reachable states. The concrete case uses its
underlying finite container's instances. Veil warns during state generation if
either canonical placeholder is selected, before it knows which updates will
run. If you know the field stays concrete, for example because all its updates
have finite footprints, suppress the warning before explicit or implicit state
generation:

```lean
set_option veil.warnHybridFields false
```

For meaningful hashing and equality in the canonical case, define higher-priority
instances for `Veil.CanonicalFieldWrapper [D₁, …, Dₙ] C` before `#gen_state` (or the
first command that generates the state implicitly).

Alternatively, consider an `individual` with a carrier implementing `TMap`
(or `TSet` for sets) if explicit finite-container operations fit your model.

#### Mutability

- **Mutable** (default): Can be modified by actions
- **Immutable**: Part of the background theory, cannot change

```lean
immutable function nextNode : node -> node  -- ring topology is fixed
mutable relation pending : node -> node -> Bool  -- messages can change
```

A constant function or relation can also be a `param` or a type-class field
introduced by `instantiate`. These are parameters of the module rather than
run-time theory values, so the compiled model checker calls them directly and
*might* runs faster; see
[ModelChecker-Guide.md](ModelChecker-Guide.md#constant-functions-and-relations).

### 5. State Generation

After declaring state components, generate the state type:

```lean
#gen_state
```

This assembles all declared state components into a single state structure
that Veil uses for verification.

### 6. Ghost Relations

Ghost relations exist only for specification purposes.
They are defined in terms of other state components:

```lean
ghost relation initial_value (n : address) (r : round) (v : value) :=
  ∀ dst, initial_msg n dst r v

theory ghost relation isMaxRound (r : round) :=
  ∀ r', le r' r
```

- `ghost relation`: Can reference mutable state
- `theory ghost relation`: Only references immutable/background theory

### 7. Initial State

The `after_init` block defines the initial state using an imperative program.
Every Veil model starts in a _default_ state (each field set to its default
value), which the `after_init` program then atomically transitions into the
initial state. The program may be non-deterministic (e.g. use `:= *`
assignments), in which case the model has several initial states:

```lean
after_init {
  leader N := false       -- no initial leader
  pending M N := false    -- no pending messages
}
```

For relation and function state, uppercase variables (like `N`, `M`) are implicitly
universally quantified. The quantified variables are bound on the right-hand
side of the assignment too, so e.g. `W N V := (V == initialValue N)` is
well-formed.

### 8. Actions, Procedures and Transitions

#### Actions

Externally visible transitions that the environment can invoke. Actions are
**atomic**: they execute either fully or not at all (if an assertion fails,
all state changes are discarded).

```lean
action send (n next : node) {
  require ∀ Z, n ≠ next ∧ ((Z ≠ n ∧ Z ≠ next) → btw n next Z)
  pending n next := true
}

action recv (sender n next : node) {
  require pending sender n
  pending sender n := false
  if sender = n then
    leader n := true
  else
    if le n sender then
      pending sender next := true
}
```

#### Procedures

Internal helper routines that can be called from actions and other procedures,
but cannot be invoked by the environment directly (Veil's `procedure`
corresponds to Ivy's `action`, whereas Veil's `action` corresponds to Ivy's
`export action`):

```lean
procedure sendToNext (payload src : node) {
  let msg := Message.mk payload src (nextNode src)
  if msg ∉ messages then
    messages := msg :: messages
}

action send (n : node) {
  sendToNext n n
}
```

Actions can themselves be called from other actions and procedures.

#### Two-State Transitions

Besides imperative `action`s, transitions can be defined directly as two-state
relations via the `transition` keyword, with the post-state accessed through
primed variables. Any field not mentioned in primed form is implicitly framed
(assumed unchanged):

```lean
transition byz {
  ∀ (src dst : node) (r : round) (v : value),
    (¬ is_byz src ∧ (initial_msg src dst r v ↔ initial_msg' src dst r v)) ∨
    (is_byz src ∧ (initial_msg src dst r v → initial_msg' src dst r v))
}
```

The imperative style is generally preferable — it tends to be more readable and
has significantly better execution performance for model checking — but the
relational style is often more convenient for environment transitions (e.g. a
Byzantine adversary), and the two styles can coexist in the same module. Veil
generates the two-state relation equivalent for every imperative action.

#### Imperative DSL Keywords

| Keyword | Description |
|---------|-------------|
| `require P` | Precondition of the transition (see below) |
| `assume P` | Assumption: executions violating `P` are discarded |
| `assert P` | Must hold (verification condition); aborts the action at runtime if false |
| `require h : P` | Like `require P`, also binding a proof `h : P` |
| `assume h : P` | Like `assume P`, also binding a proof `h : P` |
| `assert h : P` | Like `assert P`, also binding a proof `h : P` |
| `let x := e` | Local binding |
| `let x :\| P` | Non-deterministic choice satisfying `P`; no execution if no value satisfies it |
| `let x :\| h : P` | Choose `x` satisfying `P` and bind its proof as `h` |
| `let x <- pick T` | Pick arbitrary value of type `T` |
| `x := e` | State update |
| `x ← act` | Call `act` and store its result in `x` (see below) |
| `x := *` | Non-deterministic (unconstrained) state update |
| `if P then ... else ...` | Conditional |
| `if x :\| P then ... else ...` | Choose a witness for `P` if one exists; otherwise run the else-branch |
| `if x :\| h : P then ... else ...` | Also bind the proof `h` in the then-branch |
| `return e` | Return value from procedure |

`require P` is the recommended way to express preconditions. When the
enclosing action is invoked by the environment, it behaves as an assumption
(the transition is not enabled unless `P` holds); when the enclosing
action/procedure is called from another procedure, it behaves as an assertion
that the caller must satisfy.

For constrained non-deterministic choice, prefer `let x :| P` over
`pick` + `assume`: it has more efficient execution semantics, as it filters
out invalid values before continuing execution rather than discarding
executions after the fact.

`lhs ← act`, where `lhs` is a state component, a `let mut` local, or an
indexed form of either (`r a ← act`), means `lhs := (← act)`: the call `act` and
its arguments are evaluated on the state *before* the call; then the target's
index terms (e.g., `a` in `r a ← act`) are evaluated and the result is stored on the state *after* the
call. For example, if `bump` increments `k` and returns a value, `r k ← bump`
stores that value at the incremented index.

#### Proof Bindings

The `h :` forms bind a proof for use later in the current block, e.g. for
list indexing, `List.head`, or `Option.get`. Binding a proof term does not
change the semantics of the statement. For a Boolean condition, `h` proves
that it equals `true`.

For a list-valued state field `items`:

```lean
procedure read_at (i : Nat) {
  let xs := items
  require h : i < xs.length
  return xs[i]
}
```

A choice may specify the witness type (`let x : T :| h : P`) or use a flat
tuple (`let (a, b) : A × B :| h : P`). The same forms work with existential
`if`, where the witness and proof are scoped to the then-branch. Lean's
native `if h : P` (`dite`) doesn't pick witness.

**Caveat (current limitation):** To use a proof across statements, first save
the relevant mutable value in a local, as `xs` above.
Each statement reads fields afresh, so a proof about `items` may not typecheck
against a later read, even if the field has not changed.

### 9. Properties

#### Safety Properties

The main correctness properties to verify. As in `after_init`, capitalised
variables are implicitly universally quantified:

```lean
safety [single_leader] leader N ∧ leader M → N = M
```

#### Invariants

Properties that hold in all reachable states (used in inductive proofs;
`safety` is a synonym for `invariant`, used to mark the properties you
actually care about):

```lean
invariant [leader_greatest] leader L → le N L
invariant pending S D ∧ btw S N D → le N S
invariant pending L L → le N L
```

#### Assumptions

Axioms about the background theory. Assumptions can refer to `immutable`
state components, `param`s, and type-class fields, but not to `mutable`
components (to assume facts about those, use `trusted invariant`):

```lean
assumption [ring_topology] ∀ n, nextNode (nextNode n) ≠ n
```

Whenever possible, prefer stating assumptions via `instantiate` with a
typeclass from Veil's standard library (e.g. `instantiate tot : TotalOrder
node`): this bundles connected assumptions together, and concrete instances
for execution/model checking are then found automatically by Lean's typeclass
inference.

#### Temporal Properties

Temporal properties are LTL formulas over the runs of the system:

```lean
temporal [electsLeader]
  (∀ n, ∀ next, 𝒲ℱ (send n next)) ∧ (∀ s, ∀ n, ∀ next, 𝒲ℱ (recv s n next)) →
    ◇ ⌜ ∃ l, leader l ⌝

temporal [leaderStays] ∀ l, □ (⌜ leader l ⌝ → ◯ ⌜ leader l ⌝)
```

Formulas use the syntax of [Lentil](https://github.com/verse-lab/Lentil):
state predicates `⌜ P ⌝`, the action atoms `Enabled a`, `⟨ a ⟩`, `𝒲ℱ a` and
`𝒮ℱ a`, the temporal operators `□`, `◇`, `◯`, `𝑈`, `↝` (leads to) and `⇒`,
the usual connectives, and the quantifiers `∀ x, φ` and `∃ x, φ`, which bind
one variable each. The `temporal` docstring explains how Veil reads the atoms,
including partially applied actions such as `𝒲ℱ (send n)`, and the
`(only := check)` and `(only := verify)` options.

### 10. Verification Commands

To enable verification, we need to finalize the module specification:

```lean
#gen_spec
```

Then, we can use a number of verification commands to check the properties of
the module.

To check extraction without exploring the state space, use:

```lean
#gen_executable
```

This generates executable actions and the enumerable transition system used by
`#model_check` and `#simulate`, without running either command. It requires
`#gen_spec` first and can be repeated safely; later model checks reuse the
generated definitions.

#### Checking Invariants

Tries to prove, using SMT solvers, that the conjunction of all `safety` and
`invariant` clauses is an _inductive_ invariant, i.e. holds in all initial
states and is preserved by every action:

```lean
#check_invariants
```

Results are streamed into an InfoView widget. For clauses that are not
preserved, clicking on the clause reveals a _counterexample to induction_
(CTI): a pre-state satisfying the invariant, a transition, and a post-state
violating the clause. Strengthening the invariant with clauses that rule out
such (unreachable) pre-states, guided by CTIs, is the recommended way to
discover an inductive invariant.

If the solver cannot discharge a verification condition, Command + Click on
its name in the widget (or the "Insert" button) inserts the corresponding
proof stub into the editor, where you can prove it interactively using Lean
tactics. The resulting theorem is registered with `@[veil]`, which makes
`#check_invariants` use it to discharge that verification condition.

For induction VCs, inserted stubs use a compact proof command:

```lean
prove_veil_invariant_goal keep inv using wp by
  -- Prove the goal already simplified by `unveil`.
  sorry
```

The arguments select the action (or `initializer`), invariant, and VC style
(`wp` or `tr`). Use `doesNotThrow` in place of the invariant to prove the
exception VC with `using wp`. The command creates and registers the same
`@[veil]` theorem as an explicit signature: `keep_inv` for WP,
`keep_inv_tr` for TR, or `keep_doesNotThrow` for exception freedom.
It requires `#gen_spec`; if `veil.deferVCGeneration` is enabled, it generates
the deferred VCs on demand.

The complete statement is generated from the current specification, and
`unveil` runs before the user tactics. Proof edits reuse Lean's tactic
snapshots, including the initial simplification and unchanged proof prefix.
Existing explicit `@[veil] theorem` declarations remain supported.

On a raw weakest-precondition preservation statement, `by veil_frame` can prove
that an action preserves a clause by carrying it over from the pre-state.
It recognizes extracted WPs consisting of choices or guards followed by one
post-state whose fields are copied or updated. It checks that the action copies
every field the clause uses. Run it before `unveil`. The tactic syntax is in the
`Veil` scope, which `veil module` opens automatically. The tactic needs no SMT or
`grind` and fails immediately on an unsupported WP shape.

WP invariant VCs try framing before the configured solver (SMT by default).
The frame worker declines initialization goals and preservation goals that
read an updated field. Transition-relation VCs go directly to their solver.
Use `set_option veil.frame false` before VC generation to disable automatic
framing. Assertion-freedom VCs and symbolic traces use their primary discharger.

To check a single action, use `#check_action <name>`.

#### Synthesizing Invariants

`#updr` tries to prove your `safety` properties automatically. It searches
for extra `invariant` clauses that, together with your `safety` properties
and existing `invariant` clauses, hold in all initial states and are
preserved by every action. If one of your existing invariants is false,
`#updr` reports an execution that violates it.

Run it after `#gen_spec`:

```lean
#updr
```

The command reports one of these results:

- the `invariant` clauses it found.
- an execution that violates a `safety` property.
- that it could not find an invariant, and why.

If it finds clauses, click the suggestion to insert them above `#gen_spec`.
They are then ordinary `invariant` clauses, so `#check_invariants` checks
them as usual. In rare cases, `#check_invariants` rejects a clause that
depends on a state component that `after_init` does not set. The command
warns you when this can happen.

The search runs in the background and shows its progress in the infoview.

If you need a theorem without using `#check_invariants`, run
`#updr certify` followed by `#gen_theorems`. For this option, the other
options, how the search works and its limits, see the
[Invariant Synthesizer Guide](Synthesizer-Guide.md).

#### Explicit-State Model Checking

Exhaustive enumeration of the reachable states of a finite instance, checking
every `safety` and `invariant` clause in each state. The first argument
instantiates the module's parameters (`type`s and `param`s); the second gives
concrete values for the theory (`immutable`) components and can be omitted
when there are none:

```lean
#model_check { node := Fin 4 }
```

```lean
#model_check { node := Fin 4 } { nextNode := fun n => n + 1 }
```

Typeclass assumptions introduced via `instantiate` are resolved using Lean's
typeclass inference for the concrete instantiation (the model checker does
_not_ enumerate all possible instances or theories, so treat it as a testing
tool). Progress and action-coverage statistics are displayed live in an
InfoView widget; if a violation is found, Veil shows a concrete counterexample
trace. See the [Model Checker Guide](ModelChecker-Guide.md) for execution modes,
options, deadlocks, state constraints, and performance tuning.

##### Random Simulation

If you do not want exhaustive testing, you can use the `#simulate` command to
perform random walks on the state graph. Provide the type instantiation and
theory, optionally followed by the settings:

```lean
#simulate { node := Fin 3 } {} (numTraces := 2000) (maxSteps := 500) (seed := 42)
```

#### Symbolic Bounded Model Checking

Explore system behaviors with trace queries, discharged via SMT. Unlike
`#model_check`, these queries check **all** instantiations of the module's
parameters at once, but only up to a bounded number of steps:

##### Satisfiable Traces

Find an execution reaching a state:

```lean
sat trace {
  any 3 actions
  assert (∃ l, leader l)
}
```

You can also specify concrete actions to take, and optionally name the trace:

```lean
sat trace [some_progress] {
  send
  send
  recv
}
```

A query worth including in any specification is `sat trace { }` (the empty
trace): it checks that the module's assumptions are satisfiable, guarding
against vacuously-verified specifications.

##### Unsatisfiable Traces

Prove no execution of the given (bounded) shape reaches a state:

```lean
unsat trace {
  any 5 actions
  assert (∃ n₁ n₂, n₁ ≠ n₂ ∧ leader n₁ ∧ leader n₂)
}
```

Note that checking time grows exponentially with the trace length.

##### Trace Theorems

A named trace adds a theorem of that name:

- `unsat trace [n] { … }` states that no execution of the given shape exists:
  `∀ …, ¬ (init ∧ steps ∧ assertions)`, with the steps stated over the
  module's transition system (see the list under "Traces of Unknown Length").
  It is proved with the solver
  `veil.solver` names: SMT by default, trusted or reconstructed according to
  `veil.smt.trust`; `grind`, which needs no trust; or `grind+smt`, which tries
  `grind` first.
- `sat trace [n] { … }` states that such an execution exists:
  `∃ …, init ∧ steps ∧ assertions`. It is proved by replaying the trace the
  solver found: the theorem is checked by the kernel and does not depend on the
  solver, whatever `veil.smt.trust` says.

A named trace is solved before the next command, which may use its theorem. An
unnamed trace adds no theorem: it is solved in the background while the
commands after it are elaborated, and reports its result when done.

A trace whose steps are all written out can instead be given its proof with
`by`. Its theorem then has the statement of the solver's query: each step has a
tag for the action it takes (`_tr1_tag = …`) and the arguments of the actions
as variables (`_tr1_arg0_n`), and an `any action` step is a disjunction over the
actions. `veil_bmc` and `veil_trace_witness` prove the two kinds of statement:

```lean
sat trace [leader_in_3] {
  any 3 actions
  assert (∃ l, leader l)
} by veil_trace_witness

unsat trace [no_two_leaders_in_3] {
  any 3 actions
  assert (∃ n₁ n₂, n₁ ≠ n₂ ∧ leader n₁ ∧ leader n₂)
} by veil_bmc
```

The proof starts on the line of the closing `}`, or further right than the
`trace` command on a later line. A command that starts in the trace's column,
such as `set_option … in`, is the next command, not the trace's proof.

The witness instantiates each sort at the size the solver chose (`Fin k`), and
builds the module's typeclass instances (such as `instantiate tot : TotalOrder
node`) from the solver's model, proving their axioms by evaluation.
`veil_trace_witness` needs the main thread: trace commands elaborate their
theorems with `Elab.async false`, and a theorem written by hand needs
`set_option Elab.async false in`.

##### Traces of Unknown Length

`any n or fewer actions` stands for at most `n` steps, as many as the solver
chooses, and `any actions` for at most `veil.trace.maxSteps` (default 64). A
trace can have several of these lines, between its assertions and actions.
Veil reports an error if there is no trace within their bounds:

```lean
sat trace [leader_elected] minimal {
  any actions
  assert (∃ l, leader l)
}

sat trace [elected_then_quiet] {
  any 4 or fewer actions
  assert (∃ l, leader l)
  any 2 or fewer actions
  assert (∀ n m, ¬ pending n m)
}
```

Each query asks for at most `k` steps in all. It unrolls each of these lines to
at most `k` slots, each one step or one stutter (a slot that keeps the state),
so it covers every length up to `k`; when the slots could take more than `k`
steps together, the query also bounds their number. The bound starts at
`veil.trace.initialSteps` (default 8; set it to a length you know, e.g. from
`#model_check`) and doubles until a trace is found.

A named trace adds the theorem `leader_elected`: a trace exists with the length
found, proved by replaying the trace (`veil_trace_witness`), not by trusting the
solver. With `minimal`, Veil also shortens the trace until no shorter one
exists, and adds `leader_elected_minimal`: no trace has fewer steps in its
`any` lines, counted together. To shorten the trace, it first asks for one step fewer, and if
there is still a trace, halves the gap between the lengths known to have a
trace and not to (`set_option veil.trace.shrink "linear"` keeps asking for one
step fewer instead). That theorem comes from a single unsatisfiable query, trusted or
reconstructed according to `veil.smt.trust`. The search itself always asks SMT,
since traces are read from its models; with another `veil.solver` (such as
`grind+smt`), the theorem is proved again by `veil_bmc` with that solver. Veil reports the length,
the trace's states and actions, and a `sat trace` with the steps it found. The trace
widget in the infoview shows the same trace. Both leave out the stutters.

The theorems are stated over the module's step-counted reachability, line by
line of the trace, and not over the slots of the queries. With `sys` the
module's `relationalTransitionSystem`, a shortest trace of 3 steps gives

```lean
leader_elected : ∃ … th st1, sys.reachableIn th 3 st1 ∧ (∃ l, leader l) -- at st1
leader_elected_minimal :
  ∀ … th (k : Nat), k < 3 → ∀ st1, ¬ (sys.reachableIn th k st1 ∧ (∃ l, leader l))
```

where `…` are the module's sorts and typeclass instances. Each line of the
trace becomes one conjunct:

- an `any` line that starts the trace: `sys.reachableIn th k st`; a later one:
  `sys.stepsIn th st k st'`, a path of `k` steps between two states;
- `any action`: `sys.next th st st'`; `any n actions`: `sys.stepsIn th st n st'`;
- an action `a`: `∃ args, sys.tr th st (Label.a args) st'`;
- `assert P`: `P` in the current state, and, when no `any` line starts the
  trace, `sys.assumptions th ∧ sys.init th st0` first.

The minimality theorem bounds the steps of all `any` lines together
(`k₁ + k₂ < n`), and each line by its own bound when the total does not imply
it. The theorem of an `unsat trace` has the hypothesis `kᵢ ≤ capᵢ` for each
line. A trace without `any` lines is stated the same way, with no `k`s; only a
trace given its proof with `by` keeps the statement of the query.

The minimum is over every instantiation of the module (sort sizes, theory and
typeclass instances) that the trace's assertions allow. To get the minimum for
one particular configuration, state the trace `for` it (see below).

In an `unsat trace`, each of these lines means every length within its bound,
all checked by a single query. Prefer `any n or fewer actions`, which states the
bound in the trace; `any actions` takes `veil.trace.maxSteps`, whose default,
64, makes a large query:

```lean
unsat trace [one_leader_up_to_6] {
  any 6 or fewer actions
  assert (∃ n₁ n₂, n₁ ≠ n₂ ∧ leader n₁ ∧ leader n₂)
}
```

If no such trace exists, the named trace adds the theorem `one_leader_up_to_6`.
Otherwise Veil reports the counterexample, shortened to the shortest one. That
takes a few more queries, only once the claim has failed, and they trust the
solver, since they prove nothing; `set_option
veil.trace.findShortestCounterexample false` reports the first counterexample
instead. (`minimal` is for `sat trace`, where it adds a theorem.)

With `veil.smt.trust false`, the solver's proof of this query is reconstructed
in Lean and the theorem is checked by the kernel. The kernel checks each step of
the proof as a theorem of its own (`veil.smt.stepTheorems`, which Veil sets for
these queries), which keeps memory down, but the proof still grows much faster
than the query: on the ring above, 6 steps take about half a minute and 3 GB,
and 7 steps several minutes and 8 GB. For larger bounds, prove the property for
traces of every length with an invariant (`#check_invariants`).

`set_option trace.veil.trace.search true` shows the queries of the search.

##### Traces for a Concrete Theory

A trace query quantifies over every instantiation and theory. `for th`, after
the name and `minimal`, states it for one: `th : M.Theory S₁ … Sₖ` fixes the
module's sorts to `S₁ … Sₖ` and its `immutable` components to `th`'s fields.
Name the theory with an ordinary definition:

```lean
def cleanTh  : TimingLeak.Theory (Fin 2) := { reader := 1, owner := 0, victim := false }
def victimTh : TimingLeak.Theory (Fin 2) := { cleanTh with victim := true }

sat trace [victim_retires] minimal for victimTh {
  any actions
  assert (retired reader)
}
```

The theorems are then about `victimTh` alone, with no sort or theory quantified:

```lean
victim_retires : ∃ st1, sys.reachableIn victimTh 4 st1 ∧ retired reader -- at st1
victim_retires_minimal :
  ∀ (k : Nat), k < 4 → ∀ st1, ¬ (sys.reachableIn victimTh k st1 ∧ retired reader)
```
Without `for`, the minimum is over every theory the assertions allow, which can
be smaller than the minimum for any one theory.

- The sorts can be `Fin k` or an enumeration (`inductive Node | a | b`, deriving
  `DecidableEq` and `Inhabited`, and `Veil.Enumeration` to display the states).
- The module's typeclass instances (`instantiate …`, `DecidableEq`) are found by
  inference for the given sorts.
- A trace with `for` asks the solver itself and proves its own theorems, as one
  with `any actions` does: it takes no proof, and fixed steps work too.
- A state field whose values are in `Fin k` can make the solver slow to find a
  trace.

#### Checking Temporal Properties

`#temporal_check` model checks the module's temporal properties on a finite
instance, with the same arguments as `#model_check`:

```lean
#temporal_check { node := Fin 3 }
#temporal_check [electsLeader] { node := Fin 3 }
```

It explores every infinite run of the instance, including runs that never take
an enabled action, so liveness properties usually need fairness assumptions, as
in `electsLeader`. See the [Temporal Checker Guide](TemporalChecker-Guide.md).

#### Proving Temporal Properties

`prove_temporal_by` proves a temporal property for all instantiations of the
module, in the proof mode of [Lentil](https://github.com/verse-lab/Lentil):

```lean
prove_temporal_by [leaderStays]
  tclear hInit hInv   -- neither the initial state nor the invariants are needed
  tintro l
  tmonotone           -- reduce `□ (…)` to a single step
  unveil_temporal     -- turn the goal into a first-order goal about the fields
  grind
```

The resulting theorem is `leaderStays._proof`. It assumes the invariants
(`hInv`) rather than proving them; prove them with `#check_invariants`. Besides
Lentil's tactics and proof rules (e.g. WF1), Veil provides `unveil_temporal`
and `veil_solve_temporal`. See
[Examples/Liveness/TLA/Consensus.lean](../Examples/Liveness/TLA/Consensus.lean)
for a liveness proof.

Unlike `#temporal_check`, which repeats a state without successors forever,
proofs only consider runs in which every step is an action. If the system can
stop, add an action that does nothing (as `stutter` in `Consensus.lean`).
