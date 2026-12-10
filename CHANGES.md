# Unreleased

New features:
- Support for [algebraic datatypes](https://kind.cs.uiowa.edu/docs/main/user/inputs-and-outputs/algebraic-datatypes/) (ADTs), including recursive and polymorphic ADTs, constructors, testers, and selectors, as well as `match` expressions with nested patterns that are statically checked for exhaustiveness and redundancy. Each selector use generates a proof obligation that the constructor owning the field is active.
- Support for [recursive functions](https://kind.cs.uiowa.edu/docs/main/user/inputs-and-outputs/lustre/#recursive-functions), declared with the `rec` modifier, including mutual recursion. Termination is established through a mandatory `decreases` clause over integer or ADT measures. A recursive function is unrolled a bounded number of times, up to `--rec_unrollings` (2 by default): outside of compositional analyses, the recursive calls past the unrollings are left unconstrained, and the function is unrolled further whenever a counterexample reaches one, without an analysis of its own, as long as the instances of recursive functions stay under `--rec_instances` (100 by default); in a compositional analysis, they are abstracted by the function's contract, and when the analysis is also modular a call from another node is refined by unrolling the function one step at a time once the function's own analysis has proved its contract. A function with no contract to abstract it with, or declared `transparent`, is unrolled with its recursive calls left unconstrained in every analysis; an `opaque` one is always abstracted by its contract. A call applied to quantified variables is accepted, in every analysis, for a function with no contract to abstract it with, or declared `transparent`, with no assertion and no output or local variable of an array type, and whose recursive group and callees meet the same conditions or can be inlined, as for a non-recursive function: the function is then defined at the SMT level with `define-funs-rec` (with Z3 or cvc5), so that the solver knows it at every argument, including a function with array-typed inputs. The body of a function is unrolled once in the analysis that proves its contract, or as many times as `--rec_contract_unrollings` says. In a modular analysis, compositional or not, a call at constant arguments to a recursive function proved terminating is evaluated, and its value given to the solver, so that the caller needs neither a refinement nor more unrollings than `--rec_unrollings` to know it; in a compositional and modular analysis, the values of the calls that the check of a spurious counterexample evaluated are given to the refinements of the caller (`--rec_learn_values`), so that a call whose arguments the counterexample fixes needs no deeper unrolling; a call past the unrollings to a function that reads global constants is evaluated, when a counterexample is checked, with the values the counterexample gives the constants; and a recursive function is not refined for a property whose counterexample the function as it is violates, rather than its contract.
- Support for [lemmas](https://kind.cs.uiowa.edu/docs/main/user/inputs-and-outputs/lustre/#lemmas). A lemma, declared with the `lemma` keyword, states a fact about its inputs in its contract and proves it in its body by invoking other lemmas, possibly itself for a proof by induction, justified by a `decreases` clause. A lemma may also be declared without a body: its contract is then assumed rather than proved, for instance to state properties of an imported function. Lemmas are invoked in call statements, in the body of a node, a function or a lemma: their guarantees are assumed at the invocation, and their assumptions are proof obligations of the caller.
- Support for [array comprehensions](https://kind.cs.uiowa.edu/docs/main/user/inputs-and-outputs/arrays/#array-comprehensions): `(e foreach i)^n` is the array of size `n` whose element at index `i` is `e`, generalizing the constant array `e^n`, and `(e foreach i, j)^m^n` the array of `n` arrays of size `m` whose element at row `i` and column `j` is `e`. The sizes can also bound the index variables, as in `(e foreach i < n, j < m)`, the same array. A comprehension is an expression, usable in the body of a node or a function (including its assertions and properties) and in contracts, and it is compiled to a whole array definition of a fresh local variable, or of a fresh ghost variable in a contract. A global or local constant defined by a comprehension is replaced with its definition wherever it is used. `foreach` is now a reserved word.
- Sets and maps are [finite](https://kind.cs.uiowa.edu/docs/main/user/inputs-and-outputs/sets/#finiteness), and Kind 2 no longer reports a counterexample that relies on an infinite one, such as the one it gave for `exists (i: int) not (i in s)`. Sets and maps are encoded as arrays, which may be infinite, but only a quantifier over their elements (or a function called within one) can tell, and only one that a counterexample must satisfy for every element (not a `forall` in an invariant property or an `exists` in a reachable one, which it satisfies with a witness). For the sets and maps of an infinite element type that such a quantifier observes, Kind 2 first analyzes the model without the constraints that make them finite, which a proof does not need. When it finds a counterexample to a property that depends on one, it looks for one with the same inputs and finite sets, with a short time limit, and reports it if found; otherwise it runs the analysis again with the constraints and reports a counterexample only if it is found again. The constraints include the sets and maps the model does not build from others in a finite universe of their element type. Models without such a quantifier are unaffected.
- New types [`iset<T>` and `imap<K, V>`](https://kind.cs.uiowa.edu/docs/main/user/inputs-and-outputs/sets/#possibly-infinite-sets) of possibly infinite sets and maps, with the operators of sets and maps, which Kind 2 never constrains to be finite: a counterexample that relies on an infinite one is reported right away. A finite set or map can be used where a possibly infinite one is expected, but not the other way around. `iset` and `imap` are now reserved words.
- Support for the [subset and superset](https://kind.cs.uiowa.edu/docs/main/user/inputs-and-outputs/sets/) operators `<=`, `<`, `>=`, and `>` on sets.
- Support for the binary [`fby` operator](https://kind.cs.uiowa.edu/docs/main/user/inputs-and-outputs/lustre/#the-fby-operator) of Lustre V6: `e1 fby e2` is syntactic sugar for `e1 -> pre e2`. The operator is right-associative, so that `0 fby 0 fby a` is a two-deep shift register. The ternary form `fby(e1, n, e2)`, which was parsed only to be rejected as unsupported, is no longer accepted.
- Support for [restart expressions and blocks](https://kind.cs.uiowa.edu/docs/main/user/inputs-and-outputs/lustre/#restart): `restart e every r` resets the state of the expression `e` (its `->`, `pre` and `fby` operators and node calls) to its initial state at every step where `r` is true, and `restart <equations> every r end` does the same for a group of equations. A restart inside a branch of a `when` expression or block is sampled on the clock of the branch.

Improvements:
- IC3QE no longer shuts down on a system with function symbols that its quantifier elimination does not reason about: an abstract function (an imported function, a function abstracted by its contract, ...) or a recursive function defined at the SMT level. Its checks keep the symbols, and its generalization replaces each application of one by a fresh variable, with the Ackermann constraints of the applications of each symbol in the transition (equal arguments give equal values), and eliminates the fresh variables with the primed ones. A counterexample built from the generalized cubes may interpret a symbol differently at different steps: it is checked as a whole on the system, and IC3QE stops if it does not hold there.
- A formula an SMT solver answers with, an interpolant or a model value, is converted to a term, and passed between engines, in a time proportional to its size. Solvers write a formula with shared subterms as a chain of nested lets, one binding each, thousands long for an interpolant, and Kind 2 built the chain one let at a time, each by traversing its body, distributed every let over the arguments of its body while looking for the variables of the formula, imported the body of every let again when the formula reached another engine, and distributed the lets again when IC3IA took the atoms of an interpolant as predicates: a time and a memory that grew with the square of the length of the chain, and more. The solver could answer in under a second what Kind 2 then took minutes to read.
- A `div` between integer constants is evaluated with the Euclidean definition of SMT-LIB, the one the SMT solver uses for the same operator, rather than with the rounding towards zero of C and OCaml: `(-1) div 100 = -1` was reported falsifiable, with the folded constant having the value 0, although it is valid. A `mod` between constants is now evaluated too, with the same definition, and a constant division by zero is left to the solver, like a symbolic one, instead of failing with an uncaught `Division_by_zero` exception (a `mod` by a literal zero, with any dividend, failed an assertion when the range of its result was inferred from the divisor's). The semantics of [`div` and `mod`](https://kind.cs.uiowa.edu/docs/main/user/inputs-and-outputs/lustre/#integer-division-and-modulo), which differ from C's on negative operands, are now documented (#978).
- Calls of a function with the same arguments in a node are compiled to a single instance, since a function is a function of its arguments (a node is not, and its calls are not shared). The system has one copy of the function's body and of its checks per distinct call rather than per call, and a recursive function whose body repeats a recursive call, such as `if h > max(n, t) then h else max(n, t)`, has one instance per level of unrolling rather than twice as many at every level.
- The guarantees of a node abstracted by its contract are asserted under the history of its assumptions (its "sofar" flag), which k-induction saw as a free variable at the start of its window: proving an assumption obligation of the callee needed the guarantees, which needed the flag, which needed the obligation at every earlier step, and models of this shape (a node called on its own previous output, for instance) waited for the invariant generator. The flag is now stated as a candidate property of the caller, proven before it is used, so that k-induction proves such models directly.
- Candidate properties that Kind 2 generates for itself (the when-block ties, the assumption histories above, and the internal ones of IVC/MCS computation and certificate checking) no longer appear in the output, in any format, whether proved, disproved or unknown; their failure is reported through the properties they support. A candidate property given in a native input file is still reported.
- The inductive step now assumes, at every state of its path, the part of the transition relation that only constrains one state. It previously had nothing to say about the first state of the path, where the transition relation is not asserted, so a variable defined from others was assumed there without its definition. Properties that are 1-inductive are now proved at k=1 rather than at a larger k, if they were provable at all.
- Kind 2's machine-readable output is now parseable in cases where it was not. Several of them made the whole document unusable rather than the one field at fault, and the regression suite reads exit codes alone, so none of them were noticed there; it now checks that both formats parse.
  - Strings written into JSON output are escaped as JSON requires. A property expression that pretty-prints over several lines carried its newlines raw into the `expr` field; backslashes (every separator of a Windows path, for one) were passed through unescaped, and tabs and other control characters were not escaped either. Double quotes, which used to be replaced by single quotes, are now escaped and so survive a round trip.
  - Strings written into XML output are escaped as XML requires. A property name holding a double quote ended its attribute early, and the name of a monomorphized node, which carries its type arguments in angle brackets, was written raw into the `name`, `top`, `concrete` and `abstract` attributes. Ampersands are no longer escaped twice over, which used to turn a `<` in a log message into `&amp;lt;`.
  - A stream of an uninterpreted sort reports its type as the schemas describe it: `abstrName` in XML, where the name used to be written as an attribute of its own with no value at all, and a quoted `typeInfo.name` in JSON, where it was unquoted.
  - A value of an uninterpreted sort, and any other value JSON has no literal of its own for, is written as a JSON string rather than bare.
  - A constructor that takes no fields is reported like any other, as `{"constructor": ..., "args": []}`. It was written as a bare name, which is not a JSON value; the shape is now described in the output schema, along with the `expr` field of a property.
  - A counterexample holding an empty array, set or map no longer stops the JSON writer part way through the document: it has no index to take a dimension from, and was reaching an assertion instead. A dimension whose size the type does not bound (the index of a set or a map) is now reported as `null`, which the schema already allowed for.
  - The list of subnodes of a counterexample no longer ends in a trailing comma when its last entries are ones that print nothing, such as a node standing for a global constant.
- The JSON output matches the schema that describes it, `schemas/kind2-output.json`, which the test suite now checks over every model in the regression tree. Five things had drifted apart since the schema was written, and nothing was looking:
  - `isCandidate` is written as the boolean the schema calls for, rather than as a quoted string.
  - The schema knows the `Termination` property source, which arrived with recursive functions.
  - The schema knows the `adt` stream type, and the `ghost` and `constant` stream classes, all of which the output has been producing.
  - The schema accepts a machine integer of any width. The JSON output names every one of them in the general form, `uint<8>` and `sint<8>`, while the schema listed only `int8` through `uint64`. Note that the XML output names the four widths it knows as `uint8` and `int8` instead, and raises on any other; the two formats disagreeing is left for a separate change.
- `--disable IC3` disables both IC3 engines, IC3QE and IC3IA, as `--enable IC3` enables both. Since IC3 was split into the two engines, it had disabled neither of them, and a disabled engine was also run when `IC3` was enabled, as in `--enable IC3 --disable IC3IA`. The check that disables IC3 with a version of Yices 2 older than 2.6 now fires whenever either engine is enabled, including in the default configuration, where it never did.
- Kind 2 works with Yices 2.7.0, which failed every query. Kind 2 passed `--smt2-model-format` to every version of Yices 2 newer than 2.6.1, but from 2.7.0 on SMT-LIB models are the default and the option no longer exists, so `yices-smt2` exited at once. The option is now passed only to versions 2.6.2 up to 2.6.x (#1711).
- A node call in an array comprehension of constant size, under a lazy construct (a `when` expression, `and then`, `or else` or `==>`) whose condition mentions an index variable of the comprehension, is supported. This includes a temporal branch of a `when` expression, which is abstracted into a node call, as in the sliding window `(when i = 0 then s else (-1 -> pre A[i-1]) foreach i)^3`. The call is expanded into one instance per index, each made under the condition for its index; it was expanded below the condition, which still mentioned the index variable, and the normalization failed an assertion. The instances of a call activated by a condition also take their inputs through shadow variables of their own: they shared them, being named after the position of the call, and the SMT solver rejected the duplicate declarations.
- A node call of an array type in an array comprehension of constant size, whose arguments mention an index variable of the comprehension, is compiled to the instance of the call for each index. The array of the instances was indexed by the index variable of the element rather than the one of the comprehension, which left the array unconstrained, so that valid properties were reported falsifiable, as for `(F(i) foreach i)^3` where `F` returns an array. A call is now expanded over the index variables its arguments mention only: it was also expanded over the other ones, such as the index variable of an element of an array type, into instances that differed only by name. No instance is made for a comprehension of size 0, which failed with an uncaught exception.
- The properties lifted from the instances of a node call in an array comprehension of constant size, made in an operand of another call, as in `(G(F(i)) foreach i)^3`, carry the indices of their instances. They all had the same name, so that the instances shared a status, decided by whichever engine reported first, and PDR could fail on a property both falsified and proved (#1747).
- A modular analysis no longer analyzes on their own the nodes Kind 2 generates for the temporal branches of lazy constructs (a `when` expression, `and then`, `or else` or `==>`), restarts, and type ascriptions. Their properties may only hold under the condition the generated node is activated by, which the analysis of the node on its own did not know, so that a selector under a guard, as in `S?(x) ==> (true -> x.v = x.v)`, was reported falsifiable. Their properties are now checked in the calling node, as in a non-modular analysis, and with `--check_subproperties false` too, since a generated node stands for a part of the body of the calling node. In either analysis, the name of a property of a generated node no longer carries the name of the node and the position of its call: `main.clocked_expr_L5C20[L5C20].Selector[L5C29]` is now `Selector[L5C29]`, and the subtype check of a type ascription is named `TypeAscription[L4C26]` in every output format, where only the plain-text output used to name it so. The indices of the instances of a generated node expanded in an array comprehension go right after the first position in the name, before the indices of an inner comprehension, as in `Sub[L156C17][1][0].assume[L8C3]`, so that each instance of a type ascription in a comprehension is reported on its own (#1753).
- Which properties of the called nodes are checked depends on `--check_subproperties` alone, and no longer on `--slice_nodes`. With node slicing on (the default), a call that no property of the calling node depended on was sliced away, along with the properties of the called node, although `--check_subproperties true` (the default) asks for all of them to be checked, as they were with `--slice_nodes off`. They are now. The flag takes a new value, `relevant`, which checks only the properties of the calls in the cone of influence of the properties of the main node, the behavior with node slicing so far, and does so with `--slice_nodes off` and `experimental` too; the proof obligations of the called nodes outside of that cone, such as the checks of ADT selectors, are then not checked. With every value, a call is now kept for the properties of a node Kind 2 generates for a part of the calling node, such as the checks of the selectors in a temporal branch of a `when` expression, which were dropped under node slicing although they are checked in any case, and for the assumptions of the contract of the called node, which are obligations of the calling node (#1752).
- A temporal branch of a lazy construct (a `when` expression, `and then`, `or else`, `==>` or an arm of a `match` expression) in an array comprehension of symbolic size, under a condition that mentions an index variable of the comprehension, is rejected with an error saying so, as a node call in that position is. It was reported as an unbound identifier, the size of the comprehension, at the position of the type that mentions it (#1756). The same holds for a condition that mentions a quantified variable, where such a branch was analyzed outside of the quantifier and valid properties could be reported falsifiable, as in `forall (k: int) (k = 0 or else (true -> pre (x > 0)))`. A node call in an arm of a `match` expression whose scrutinee mentions such a variable is now rejected as well, as it is in a branch of a `when` expression (#1759).
- A temporal branch of a lazy construct, or a restart, that uses a variable whose type mentions a constant of the node, such as an input of type `int^n` where `n` is a constant input, is supported. The node it is abstracted into now takes the constant as an input as well; it was unbound there, and the model was rejected (#1759).
- IC3IA no longer reports a spurious counterexample for a valid quantified property whose proof needs the abstraction refined, as in `forall (j: int) (true -> pre y > 0)` under `assert y > 0`, when the interpolating solver is MathSAT, the default. MathSAT does not support quantifiers, and it was not refused them either: it answered the refinement query with a model that violates the quantified definition, which IC3IA took for a genuine counterexample, so that a run with the default engines could end with the property both proved by k-induction and falsified by IC3IA. IC3IA now declines such a system, with a warning, when a refinement is needed and the interpolating solver is MathSAT, or OpenSMT, which refused the quantifiers with a runtime failure; a quantified property it settles without refining is still proved, and with Z3qe or cvc5qe the others are proved too. The decline looks at the system the property is checked on, which slicing reduces to what the property depends on: with `--slice_nodes off`, a quantified property of a node blocks the refinement of its unquantified siblings as well. MathSAT is now also refused as the main solver (`--smt_solver MathSAT`) for a system with quantifiers, as OpenSMT is, since every engine took its answers for genuine (#1840).
- IC3IA declines a system, with a warning that names the property, when SMTInterpol answers that it does not support the interpolation query a refinement of the abstraction needs, which it does over a formula with a quantifier whose variable is used, as in `forall (j: int) (j = 0 => (true -> pre y > 0))`: its interpolation procedure takes quantifier-free input only. IC3IA failed an assertion on the reply and ended with a runtime error. A property IC3IA settles without refining is still proved; Z3qe and cvc5qe prove the others. An error reply to an interpolation query is now reported as a failure of the solver; it was read as no interpolant at all, and IC3IA looped on the same spurious path until the timeout. When IC3IA declines a system, the interpolating solvers it suggests are those that support the system the property is checked on: a quantified property in a node that calls an imported function is supported by none of them, nor is a property over integers and machine integers that uses an imported function, and each decline sent the user to a solver that declined it in turn. With Z3qe and cvc5qe, IC3IA no longer declines a property because the node uses an abstract function the property does not depend on, which slicing leaves out of the system the property is checked on, and each decline is reported once per property rather than once for each of the two directions IC3IA runs in. Every decline names the property. With SMTInterpol, a refinement over machine integers is declined with a warning; it ended the engine with a runtime failure (#1842).
- The refinement type of a quantified variable is a lazy guard of the body, as [documented](https://kind.cs.uiowa.edu/docs/main/user/inputs-and-outputs/arrays/#concise-refinement-type-syntax): `forall (k: T | Q(k)) P(k)` means `forall (k: T) Q(k) ==> P(k)`, and `exists (k: T | Q(k)) P(k)` means `exists (k: T) Q(k) and then P(k)`. A node call in the body was made at every step, so that the assumptions of the called node were required even when no value of `k` satisfies `Q(k)`, and `forall (k: int | 0 <= k and k < 0) mk(x)[k] = x` reported the assumption of `mk` falsifiable. A call whose arguments do not mention the quantified variables is now made at the steps where some values of the variables satisfy the lazy guards it is under, and the assumptions of the callee are only required there. A node call, or a temporal branch of a lazy construct, which is abstracted into one, is now accepted under guards that mention quantified variables (including an arm of a `match` expression whose scrutinee mentions them) when each condition of the guards either does not mention the variables or does not change over time, as in `forall (k: int) 0 <= k and k < n ==> (x > 0 ==> (true -> pre x > 0))` for a constant `n`; it was rejected (#1756, #1759, #1837). A guard with a condition that mentions them and changes over time, such as `k = c` for an input `c`, is still rejected for a node call or a temporal branch, since each value of `k` selects it at different steps; a call to a function, which has no state, is accepted under any guard. A quantified variable in an argument of such a call, or in such a temporal branch, is still rejected (#1849).
- With `--lus_push_pre true`, `pre (a[i])` reads the array at the previous value of the index, as it does without the option: `pre` was pushed into the array alone, giving `(pre a)[i]`, which reads the previous array at the current index, and reported spurious counterexamples for an index that changes over time. The same holds for a map access `pre (m[k])` (#1464).
- A constant index out of the bounds of a constant array literal or constructor, in the body or the contract of a node, is no longer an error: the access generates a bounds obligation like any other, which a lazy guard around it discharges. It was rejected even under a guard that never holds, as in `when k >= 0 then c[k] else 0` for a constant `k = -1`, and a negative index failed with an uncaught exception. In a constant, a type (including the type of a quantified variable) and the measure of a `decreases` clause, where no obligation guards the access, it is still rejected, and so is a negative index.

Breaking changes:
- The clock operators `merge`, `when` as a sampling operator (`e when c`), `current`, `activate` and `condact`, and the restart of a node call `(restart N every r)(args)`, are no longer supported. `when` expressions and blocks, which evaluate only their selected branch, and restart expressions and blocks replace them; the [documentation](https://kind.cs.uiowa.edu/docs/main/user/inputs-and-outputs/lustre/#restart) shows the correspondence. `merge`, `activate`, `condact`, `current`, `initial` and `default` are no longer keywords.
- A restart is rejected in the body and the contract of a function, as `pre` and `->` are: it resets the state of what it restarts, and a function has no state. It used to be accepted, and a recursive function that restarted another one made the analysis fail an assertion.
- Yices 1, through its native input format, is no longer supported as an SMT solver: `--smt_solver Yices` and `--yices_bin` are removed. Yices 2 remains supported with `--smt_solver Yices2`.
- The `--smt_logic` option is removed. The logic declared to the SMT solvers is always inferred from the input system, which was the default (`--smt_logic detect`).
- The element-wise definitions of arrays, `A[i] = e`, are no longer supported: Kind 2 rejects them with an error that suggests an array comprehension, `A = (e foreach i)^n`, instead. A definition that refers only to previous values of the array (under `pre`) is written as a comprehension; one that defines an element from other elements of the current value of the array, as in `A[i] = if i = 0 then 0 else A[i-1] + 1`, is written with a recursive function, which takes the previous value of the array as an argument when the definition also refers to it, as in `A[i] = 0 -> (if i = 0 then pre A[i] + 1 else A[i-1])`. A definition in the arms of a match block from the variables of the arms is written outside the block, from a local variable the arms define. The dependency analysis that checked that such definitions were well founded is removed with them; see the [documentation](https://kind.cs.uiowa.edu/docs/main/user/inputs-and-outputs/arrays/#element-wise-definitions) for how to translate them.
- A user-written [array access](https://kind.cs.uiowa.edu/docs/main/user/inputs-and-outputs/arrays/#out-of-bounds-accesses) `A[i]`, and an element update `A[i := v]`, now generate a proof obligation that the index is within the bounds of the array, reported as a property named `ArrayBounds[L<line>C<column>]` and positioned at the index. Models that access an array at an index they do not establish to be within bounds report a new failing property. As for ADT selectors, the obligation is discharged by the lazy constructs (`==>`, `and then`, `or else`, `when` expressions and `when` blocks), but not by their eager counterparts (`=>`, `and`, `or`, `if` expressions and `if` blocks); the type of the index, an assumption of the contract, or the refinement type of a quantified variable may also establish the bounds. An access that is within bounds whatever the state, such as a constant index into an array of constant size or the index variable of a comprehension over an array of the same size, generates no obligation.
- `--smt_trace` now takes a boolean value, like the other boolean options: write `--smt_trace true` rather than `--smt_trace`. It used to be a switch with no value, so `--smt_trace true` took `true` for the input file.
- [Proof production](https://kind.cs.uiowa.edu/docs/main/user/advanced-features/proofs/) (`--proof true`) now requires cvc5 1.5.0 or later, and the proofs are checked with Ethos 0.3.0 against the CPC signatures of cvc5 1.5.0, which `proofs/get-ethos-checker` now downloads. Earlier versions of cvc5 write proofs that these signatures do not accept.

# Kind 2 v3.0.0

New features:
- New [map](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/11_maps.html) and [set](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/10_sets.html) types.
- Support for structural equality for [arrays](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/2_arrays.html#structural-equality), [maps](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/11_maps.html), and [sets](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/10_sets.html).
- Bottom-up type inference for [polymorphic](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/1_lustre.html#polymorphic-nodes) node and function calls (using base types only).
- New syntax for specifying [contracts](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/1_lustre.html#contracts).
- New [type ascription](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/4_refinement_types.html#type-ascription) operator.
- New [conditional expression](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/1_lustre.html#conditional-expressions) and [blocks](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/1_lustre.html#when-blocks) with lazy semantics, and [short-circuiting versions](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/1_lustre.html#short-circuit-boolean-operators) of 'and', 'or', and '=>'.
- Support for [machine integers](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/3_machine_ints.html) of arbitrary concrete size, including generation of invariant candidates.
- New built-in operator [choose](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/1_lustre.html#nondeterministic-choice-operator). Like `any`, it denotes an arbitrary stream of values, but the value is determined by the free variables in the predicate, effectively behaving like a function of those variables.
- Support for subranges with [symbolic constant bounds](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/12_subranges.html#symbolic-bounds).
- Support for quantifiers in refinement type predicates.
- Support for a [concise refinement type syntax](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/2_arrays.html#concise-refinement-type-syntax) for quantified variables (e.g. `forall (i: int | i > 0)`).
- New safety [proof production](https://kind.cs.uiowa.edu/kind2_user_doc/9_other/5_proofs.html) feature based on the new cvc5 CPC proof format (replaces LFSC); compatible with cvc5 1.3.2.
- Support for Bitwuzla as an [interpolating solver](https://kind.cs.uiowa.edu/kind2_user_doc/1_techniques/4_ic3.html#ic3-ia-options).
- New [contract monitor](https://kind.cs.uiowa.edu/kind2_user_doc/9_other/14_contract_monitor.html) feature to check a given trace satisfies a contract.
- Verification of constant definitions and realizability checks of free constants (a.k.a system parameters) with refinement types (see [documentation](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/4_refinement_types.html#constants) for more details).

Improvements:
- Fixed multiple issues across different functionalities, including:
  - Handling of arrays and quantified formulas.
  - Monomorphization of polymorphic calls.
  - Assumption checks for calls to inlined functions in contracts.
  - Division by zero errors.
  - Invariant generation engine.
  - Encoding of history constructor over ghost variables.
  - Type checking and syntax checks.
- Minor fixes in JSON output.
- Property expressions are displayed together with their name in the summary (it can be disabled by passing `--show_props false`).
- Lifted upper bound constraint for Yojson dependency.
- Updated parser code for compatibility with Menhir >= 20260112.

Breaking changes:
- [Frame block](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/1_lustre.html#frame-conditions) initialization: Initialization values are now only provided in branches of `if` blocks where variables are left undefined.
- New syntax for [polymorphic types/nodes/contracts](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/1_lustre.html#polymorphic-nodes).
- New syntax for constructing/accessing [tuples](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/9_tuples.html).
- New element update syntax for [tuples](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/9_tuples.html#element-update), [records](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/13_records.html#element-update), and [arrays](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/2_arrays.html#element-update).
- Abstract [functions](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/1_lustre.html#functions) are now strictly enforced to behave as mathematical functions.
  - This behavior is no longer configurable via the `--enforce_func_congruence` flag, which has been removed.
  - For functions, the scope of assumptions is the current timestep only, as opposed to nodes where the scope extends to all previous timesteps.
- [Undefined outputs](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/1_lustre.html#underspecified-outputs) are no longer allowed in node/function bodies. Instead, `choose` or `any` are required to set the variable to an underspecified value.
- [Abstract types](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/7_abstract_types.html) are no longer assumed to be over infinite domains, and quantification over them is now allowed.
- Removed old Lustre front end.
- Removed the option to compile to Rust.
- Counterexamples:
  - In terminal output, booleans are now printed as `tt` and `ff`.
  - In XML/JSON, the "active mode" section is replaced by individual evaluations for assumptions, guarantees, and ensure/require constraints.
- Test Generation:
  - [Traces](https://kind.cs.uiowa.edu/kind2_user_doc/9_other/3_test_generation.html#generating-test-cases) now use the same JSON format as the interpreter input.
  - Oracles for monitoring contract satisfaction are no longer generated (use the new contract monitor instead).
- Parentheses are no longer allowed for [tuple values](https://kind.cs.uiowa.edu/kind2_user_doc/9_other/8_interpreter.html#tuples) in the JSON interpreter input, as they are not valid JSON.
- Calls to nodes/functions without outputs are no longer supported.

Other changes:
- Replace regression test script with one based on `pytest`.
- The default value of `--bmc_check_unroll` is now false.


# Kind 2 v2.3.0

New features:
- Support for [polymorphic](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/1_lustre.html#polymorphic-nodes) user types, nodes, functions, and contracts
- New `transparent` and `opaque` modifiers to control the abstraction and refinement of nodes and functions
- Support for function calls with arguments that contain quantified variables and symbolic indices, if they can be inlined
- Support for OpenSMT as a backend solver

Improvements:
- Support for system parameters with refinement types
- Option (`--lus_main_type`) to specify a refinement type for realizability analysis
- Ensure results are printed in JSON/XML output, even if computation of deadlocking trace fails
- Fixed bugs when checking the realizability of a node's environment
- Fixed bug when the `history` type constructor was used in a contract
- Fixed and improved the handling of array definitions and quantified expressions
- Fixed several bugs related to casting machine integers to integers
- Other fixes and improvements in the Lustre front end

Changes:
- Allow calls to nodes and functions with both a body and a contract inside a contract

# Kind 2 v2.2.0

New features:
- Support for [refinement types](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/4_refinement_types.html)
- A new built-in operator, [any](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/1_lustre.html#nondeterministic-choice-operator), to denote an arbitrary stream of values
- Realizability checks for contracts of non-imported nodes and refinement types
  - It also checks the realizability of a node's assumption. The check can be disabled by passing `--check_environment false`
- A new type constructor, [history](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/6_history_type.html), to refer to an unbounded number of previous values of a stream
- Automatic [generation of assumptions](https://kind.cs.uiowa.edu/kind2_user_doc/9_other/13_assumption_generation.html) to ensure the satisfaction of a node's properties

Improvements:
- Optimized encoding of counters in reachability queries
- Fixed issue where checks on assumptions of called nodes were not instantiated if an intermediate node has no properties
- The new version applies slicing per IC3IA engine instance

Changes:
- For imported nodes and functions, Kind 2 now assumes conservatively that each output stream depends on the current values of all inputs. The user must refine the model to avoid false positives of circular dependencies
- A call to a node without a contract but with at least one output that has a subrange type is now abstracted. Subrange types are now treated as a special case of refinement types, handled as an extension of the contract's node, or as the sole specification if none is provided
- Undefined initial values and values of undefined output streams with a subrange type range over the base integer type
- The type of constants must be provided in their declaration
- Invariant generation engines now always start generating invariants from the top

# Kind 2 v2.1.1

This release includes some minor improvements and various fixes. Notably:

- Fix soundness bug in IC3IA engine
- Allow variables with subrange types in the interface of a contract node
- Accept new versions of cvc5 for proof production (up to 1.1.0)


# Kind 2 v2.1.0

This release includes multiple improvements and bug fixes. Notably:

- Add new option for printing the set of viable states of a realizable contract (`--print_viable_states`).
- Allow the second argument of a shift operator to be non-constant.
- Add support for the latest versions of SMT solver Bitwuzla (v0.1.1 and above).
- Fix compatibility issue with OCaml 5.0.0+
- Fix printing of values of stateless variables in counterexamples (bug introduced in v2.0.0).
- Fix several bugs related to the definition and use of arrays in Lustre models.
- Add static checks on the definition of global subrange constants.
- Accept `param` keyword for the declaration of system parameters (global constants without a definition).
- Add subrange and enum constraints on system parameters.
- Fix type checking and handling of constant node arguments.
- Other improvements and bug fixes in the Lustre front end.


# Kind 2 v2.0.0

New features:

- Support for SMTInterpol as a backend solver.
- New IC3 engine based on Implicit (Predicate) Abstraction:
  - Supported interpolating SMT solvers: MathSAT, SMTInterpol, and OpenSMT.
  - Generation of interpolants with Z3 and cvc5 supported through built-in method based on QE.
  - See [documentation](https://kind.cs.uiowa.edu/kind2_user_doc/1_techniques/4_ic3.html) for more details.
- Support for subrange types with an open end:
  - `type T = subrange [*,N] of int`
  - `type T = subrange [N,*] of int`

Improvements:

- Add additional non-vacuity check for contract modes.
  - The new check considers only the info of the contract.
- Optimize performance of counterexample reconstruction.
- Fix handling of reachability properties in compositional-modular analysis.
- Fix simulation of systems with imported subnodes.
- Fix logic setting for Yices 2.
- Fix logic setting and constant declaration in certificates.

Changes:

- Add `--exit_code_mode` option to control exit code convention.


# Kind 2 v1.9.0

New features:

- Add support for `elsif` clauses in If-Then-Else constraints.
- Add dedicated syntax for reachability properties of the form:
  - `check reachable P [from <int>] [within <int>]`
  - `check reachable P at <int>`
  The modifiers `from`, `within` and `at` allow users to specify a lower and upper bound on the number of execution steps in the witness trace.
- Add dedicated syntax for conditional properties of the form:
  - `check A provided B`
- Add non-vacuity checks for conditional properties and contract mode implications.
- Add command-line options `--check_reach` and `--check_nonvacuity` that allow users to enable/disable reachability and non-vacuity checks.
- Add command-line options `--print_cex` and `--print_witness` that allow users to enable/disable printing of counterexamples and reachability witnesses.
- Add command-line options `--dump_witness` and `--dump_deadlock` that allow users to dump witnesses and deadlocks to files. Note: Kind 2 already supported the command-line option `--dump_cex`.

Improvements:

- Fix underreporting issue in the computation of conflicting constraints (bug introduced in v1.6.0).
- Fix reporting of contract mode elements in IVCs and conflicting constraints (bug introduced in v1.8.0).
- Fix setting of SMT-LIB logic for the non-linear combination of integers and reals.
- Fix computation of dependencies for clock operators in new the Lustre front end.
- Other fixes and improvements in the new front end.

Changes:

- New backward-incompatible convention for exit codes.
  - Now Kind 2 follows the POSIX convention of returning `0` for successful checks.
  - See [documentation](https://kind.cs.uiowa.edu/kind2_user_doc/3_output/3_exit_codes.html) for more details.
- Add `--fake_filepath` option for LSP server.


# Kind 2 v1.8.0

New features:

- Add syntax for If-Then-Else constraints and Frame Condition constraints (see [documentation](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/1_lustre.html#if-statements-and-frame-conditions)).
- Add support for SMT solver Bitwuzla.
  - Its predecessor, Boolector, is no longer supported.
- Add option `--flatten_proof` to break down LFSC proofs into a sequence of lemmas.
  - This option helps reduce the memory footprint of the LFSC checker and improve its performance as the proof for each lemma is verified by the LFSC checker independently.

Improvements:

- Fixes and improvements solving machine integer problems:
  - Support for non-standard bit-vector constants and symbols returned by MathSAT and Z3
  - Fix path compression bit-vector encoding in minimization of set of invariants.
- Fixes and improvements in the new Lustre front end.


# Kind 2 v1.7.0

New features:

- Support for new SMT solver cvc5.
  - Its predecessor, CVC4, is no longer supported.
- A revamp of Kind 2's proof production facility:
  - The new version replaces CVC4 with cvc5 as the main back-end proof-producing SMT solver.
  - It produces more detailed proofs and covers a wider range of input models.
  - The new proofs are still processable by the external proof checker LFSC.

Improvements:

- Support for unary negation and subtraction of unsigned machine integers.
- Fix invariant pruner: some non-trivial one-state invariants were not included in certificates.
- Fix problem with reported locations in IVC output.
- Fix selection of logic in computation of MCS.
- Fix version detection of SMT solvers.
- Multiple fixes and improvements in the new Lustre front end.


# Kind 2 v1.6.0

New features:

- A new implementation of Kind 2's language front end with:
  - Support for forward references to nodes and modes in contracts.
  - Individual namespaces for imported contracts.
  - Enhanced type checking of composite data types.

  Internally, the new implementation follows a multi-pass approach more strictly.
  This should facilitate the extensibility and maintenance of the new front end.
  Although we strongly encourage users to use the new front end,
  the old front end can still be enabled for now by passing
  `--old_frontend true` to Kind 2.

Improvements:

- Fix issue where the inductive step check could incorrectly declare a property
  k-inductive after a contract has been refined in compositional verification.
- Fix bug in minimization of set of invariants.
- Fix XML and JSON output produced by the certificate generation post-analysis.
- Include various updates and fixes to the realizability and
  satisfiability checks of contracts. Now there is a flag to (de)activate
  the computation of a deadlocking trace, `--print_deadlock`, and a flag to
  (de)activate the satisfiability check of an unrealizable contract,
  `--check_contract_is_sat`.

Changes:

- New default behavior: if no node is marked as a main node,
  Kind 2 considers _all_ the top nodes for analysis.
- Functional congruence is only enforced on abstract functions when
  the flag `--enforce_func_congruence` is true (default: false).
- Make Kind 2 compatible with recent versions of Menhir (20211230 and later).
- Remove two experimental post-analyses: invariant logging and silent contract loading.
- Remove support for automata.


# Kind 2 v1.5.1

This release includes performance improvements and various fixes. Notably:

- Improve performance of realizability checks with Z3.
- Fix realizability check of imported functions.
- Fix realizability check when `--ae_val_use_ctx` is false (bug introduced in v1.5.0).
- Fix generation of tracing information when a contract is proven unrealizable.
- Fix shape of generated invariant candidates when `--invgen_all_out` is true.
- Fix generation of SMT-LIB 2 certificates.
- Make Kind 2 compatible with the latest version (5.1.4) of the OCaml bindings for ZMQ.

In addition, this version adds support for a new Visual Studio Code
[extension](https://github.com/kind2-mc/vscode-kind2) for Kind 2.

Thanks to Andreas Katis for his feedback and bug reports.


# Kind 2 v1.5.0

New features:

- Print a deadlocking trace and a set of conflicting constraints when a contract is proven unrealizable.
- Multiple nodes can be annotated as main nodes so that analysis results for common subnodes are shared in modular analysis.
- New option to dump each counterexample to a file (`--dump_cex`).

Improvements:

- Require and ensure clauses of contract modes are eligible elements for IVCs and MCSs when the contracts category is selected.
- Print values of (free) constants in counterexamples.
- Print summary before terminating when CTRL-C is pressed.
- Prevent invariant generation engine from crashing when processing global constants.
- Fix handling of XOR operator in IC3.
- Fix minor issues in IVC/MCS module.
- Other bug fixes and enhancements.

Changes:

- Kind 2 now requires:
  - OCaml 4.09 or later
  - Dune 2.7 or later

Thanks to M. Anthony Aiello, Andreas Katis, and
Amos Robinson for their feedback and suggestions.


# Kind 2 v1.4.0

New features:

- New option for checking contracts of imported nodes (see [documentation](https://kind.cs.uiowa.edu/kind2_user_doc/9_other/12_contract_check.html)).
  - Current checks: realizability and satisfiability checking.

Improvements:

- Improve compositional reasoning about assumptions of called nodes.
  - See issue [#736](https://github.com/kind2-mc/kind2/issues/736) for more details (thanks to Amos Robinson).
- Print values of ghost variables in counterexamples.
- Fix and update bounds checking feature for subrange streams.
  - Thanks to Aaron Carroll, Amos Robinson, and Vivian Ye-Ting Dang for their bug reports.
- Fix issue in MUST set generation when a single MIVC is computed.
- Accept fractions in JSON input for interpreter.
- Other bug fixes.

Changes:

- Always check node calls are safe, not only in compositional mode.
- Set `check_subproperties` flag to true by default.
  - Ignored if modular analysis is true.
- Abstract call only if contract has at least one guarantee or one mode.


# Kind 2 v1.3.1

This release includes performance improvements and various fixes. Notably:

- Fix soundness issue in path compression when there are temporal dependencies
  between input values.
  - Thank you to M. Anthony Aiello for finding this bug.
- Fix bug in extraction of an active path during IC3 generalization.
- Improve IC3 performance over large models that contain reals or machine integers.
- Fix issue reading models from the latest version of Z3 (4.8.10).
  It caused a runtime error during IVC generation.


# Kind 2 v1.3.0

New features:

- Computation of [Inductive Validity Cores](https://kind.cs.uiowa.edu/kind2_user_doc/9_other/10_inductive_validity_core.html) and [Minimal Cut Sets](https://kind.cs.uiowa.edu/kind2_user_doc/9_other/11_minimal_cut_set.html).
- Invariant generation for machine integers.
  - Engine names: INVGENMACH and INVGENMACHOS.
- IC3 model checking engine for machine integers.
  - The pre-image computation is based on quantifier elimination over bit-vectors.
  - It requires SMT solver Z3 at this time.
- Support for abstract types ([#594](https://github.com/kind2-mc/kind2/pull/594), thanks to Amos Robinson).
- Support for SMT solvers Boolector and MathSAT.
  - It requires the develop version of Boolector at this time (commit 5d18baa and later).
- New command-line option to only parse Lustre inputs (`--only_parse true`).

Improvements:

- Support for version 1.8 of SMT solver CVC4.
- Improved support for [machine integers](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/3_machine_ints.html).
- Reduced number of activation literals used in BMC encoding.
- Fixed returned exit code for modular analysis ([#684](https://github.com/kind2-mc/kind2/pull/684)).
- Other bug fixes.

Changes:

- Removed CZMQ sources and OCaml bindings for CZMQ from the Kind 2 repository.
  - Kind 2 now requires [ZMQ](https://zeromq.org/) 4.x or later to be installed on your system.
- Replaced old build system with new one based on [dune](https://dune.build/) and [OPAM](https://opam.ocaml.org/).
  - See [README](README.rst) file for new requirements and installation instructions.


# Kind 2 v1.2.0

New features:

- Support for [machine integers](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/3_machine_ints.html).
- Option to output results in [JSON format](https://kind.cs.uiowa.edu/kind2_user_doc/3_output/2_machine_readable.html).
- [Interpreter](https://kind.cs.uiowa.edu/kind2_user_doc/9_other/8_interpreter.html) accepts input values in JSON format.

Many bug fixes!


# Kind 2 v1.1.0

This new version features many internal improvements as well as several new
features over v1.0.1 (more than 300 commits):

- Support for Scade 6 automata (see [documentation](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/1_lustre.html#hierarchical-automata))
- Support for Scade 6 arrays
- Arithmetic invariant generation: up to v1.0.1, the main invariant generation
  technique besides the IC3 engine was boolean template-based invariant
  generation. This technique can discover equalities and implications between
  predicates over the state variables of the system.

  The technique has been extended to arithmetic terms (`int` and `real`): Kind
  2 can discover equalities and orderings (`<=`) between arithmetic terms mined
  from the input system.

  The boolean, integer and real template-based invariant generation techniques
  all come in two flavors: one-state which can only relate terms over the
  current state, and two-state which can relate terms mentioning the current
  and the previous state.

  Each of them runs as a different process at runtime. By default, only the
  following are active:

  - INVGENOS (one-state boolean)
  - INVGEN (two-state boolean)
  - INVGENINTOS (one-state integer)
  - INVGENREALOS (one-state real)
- Several features distinct from the actual verification process were
  introduced in Kind 2 v1.0.0: certification, contract generation, compilation
  to Rust, and test generation.

  These features are now aggregated under the term [*post-analyses*](https://kind.cs.uiowa.edu/kind2_user_doc/9_other/1_post_analyses.html).
  Most of them have been improved and v1.1.0 introduces a post-analysis:
  [invariant logging](https://kind.cs.uiowa.edu/kind2_user_doc/9_other/7_invariant_logging.html). This feature attempts to log
  strengthening invariants discovered by Kind 2 as a contract.
- *Silent contract loading* attempts to load contracts generated by Kind 2
  during previous runs as candidate properties for the current run (see
  [documentation](https://kind.cs.uiowa.edu/kind2_user_doc/9_other/1_post_analyses.html#silent-contract-loading))


# Kind 2 v1.0.1

- Read files on standard input in Lustre format


# Kind 2 v1.0.0

This new version brings many new features and improvements over v0.8 (more
than 800 commits).

NB:

- Kind 2 now requires OCaml 4.03 or higher

New features:

- 2-induction: makes Kind 2 react quicker to *good strengthening invariants*
  discovered by invariant generation
- Assume/guarantee-based contract language with modes as Lustre annotations (see [documentation](https://kind.cs.uiowa.edu/kind2_user_doc/2_input/1_lustre.html#contracts))
    - specification-checking: before checking a node with a contract, check
      that the modes from the contract cover all situations allowed by the
      assumptions (implementation-agnostic mode exhaustiveness)
- Compositional reasoning: `--compositional` (see [contract semantics](https://kind.cs.uiowa.edu/kind2_user_doc/9_other/2_contract_semantics.html))
    - abstraction of subnodes by their contract
- Modular analyses: `--modular`
    - Kind 2 traverses the node hierarchy bottom-up
    - applying the analysis specified by the other flags to each node
    - reusing results (invariants) from previous analyses when relevant
    - allows refinement when used with compositional reasoning
- Compilation from Lustre to [Rust](https://www.rust-lang.org/): `--compile`
- Mode-based test generation: `--testgen`
    - explores the DAG of activeable modes from the initial state up to a depth
    - generates witnesses as traces of inputs logged as XML files
    - compiles the contract as an executable oracle in
      [Rust](https://www.rust-lang.org/): reads a sequence of inputs/outputs
      values for the original node on `stdin` and prints on `stdout` the
      boolean values the different parts of the contract evaluate to
- Generation of certificates and proofs: `--proof` and `--certif`
    - produces either SMTLIB-2 certificates or LFSC proofs
    - distributed with LFSC proof rules for k-induction
    - requires CVC4, JKind and the LFSC checker for proofs
    - generate proofs skeletons for potential holes
- Support for forward references on nodes, types, constants and contracts
- Output and parser for native (internal) transition system format
- Contract generation: `--contract_gen`
  - Very experimental: the modes generated might not be exhaustive and the
    check exhaustiveness check might fail
  - This feature's main goal, for now, is to help users get started with
    contracts by generating a contract stub partially filled with invariants
    discovered by invariant generation

Improvements:

- Flags are now organized into modules, see `--help` and `--help_of <module>`
- Mode information (when available) to counterexample output
- Optimized invariant generation
- Named properties and guarantees
- Colored output
- No more dependencies on Camlp4
- Strict mode to disallow unguarded pre and undefined local variables
- Many bug fixes and performance improvements
- Added mode information (when available) to counterexample output
- Rewrote invariant generation from scratch: much faster now
- czmq fixes: there should be no process still running after Kind 2 exits

Refer to the [user documentation online](https://kind.cs.uiowa.edu/kind2_user_doc/) for more details.


# Kind 2 v0.8.0

- Optimize IC3/PDR engine, add experimental IC3 with implicit abstraction 
- Add two modular versions of the [graph-based invariant generation from PKind](http://link.springer.com/chapter/10.1007%2F978-3-642-20398-5_15).
- Add path compression in k-induction
- Support Yices 1 and 2 as SMT solvers 
- Optimize Lustre translation and internal term data structures
- Optimize queries to SMT solvers with check-sat with assumption instead of push/pop
- Return Lustre counterexamples faithful to input by undoing optimizations in translation
- Improve output and logging
- Many bug and performance fixes
- Web service to accept jobs from remote clients

Refer to the [user documentation](https://kind.cs.uiowa.edu/kind2_user_doc/home.html#kind-2) for more details.
