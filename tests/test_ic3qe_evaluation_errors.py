"""IC3QE evaluates a formula in a model to generalize a counterexample.

The evaluation raised an exception on the signed remainder of bit-vectors if
an operand is zero, and on their divisions and remainders if the divisor is
zero. IC3QE dropped the formula it could not evaluate from the generalization,
found counterexamples that do not exist, and stopped without an answer; or it
stopped on the exception itself.

A formula IC3QE cannot evaluate is kept as it is, with its Boolean operators.
The elimination of quantifiers of integers, which takes literals only, stopped
the engine on these. It must leave them to the solver instead.
"""

import pytest

from conftest import run_kmoxi_process, query_answer


def system(logic, variables, init, trans, bad):
    return f"""(set-logic {logic})
(define-system main :input () :output ({variables}) :local ()
  :init {init} :trans {trans})
(check-system main :input () :output ({variables}) :local ()
  :reachable (bad {bad})
  :query (q (bad)))
"""


# The flag b is set from x = 0 only, whose signed remainder is zero
remainder = system(
    "QF_BV", "(x (_ BitVec 4)) (b Bool)",
    "(and (= x {init}) (not b))",
    "(and (= x' x)"
    " (or (and (= (bvsrem x #x3) #x0) (bvult x #x2) b')"
    " (and (not (= x #x0)) (not b'))))",
    "b")


def division(op, value, bad):
    return system(
        "QF_BV", "(x (_ BitVec 4)) (y (_ BitVec 4)) (r (_ BitVec 4)) (c (_ BitVec 2))",
        "(and (= x #x5) (= y #x0) (= r #x0) (= c #b00))",
        f"(and (= x' x) (= y' y) (= c' (bvadd c #b01)) (= r' ({op} x y)))",
        f"(and (= c #b11) ({bad} r {value}))")


# The evaluation takes a division by zero as zero, but the solver any value, so
# the model of a step from y = 0 may satisfy no disjunct when it is evaluated
def undecided(step, bad):
    return system(
        "QF_NIA", "(x Int) (y Int) (z Int) (p Bool) (q Bool)",
        "(and (= x 5) (= y 1) (= z 0) (not p) (not q))",
        f"(and (= x' x) (= y' y) (= p' p) (= q' q) {step})",
        f"(= z {bad})")


undecided_steps = {
    "or": "(or (= z' (div x y)) (and (or p q) (> z' 5)))",
    "implies": "(=> (not (= z' (div x y))) (and (or p q) (> z' 5)))",
    "not-and": "(not (and (not (= z' (div x y)))"
               " (or (and (not p) (not q)) (not (> z' 5)))))",
    # The literals chosen in these contradicted the formulas kept, and IC3QE
    # did not terminate
    "xor": "(xor (= z' (div x y)) (and (or p q) (> z' 5)))",
    "distinct": "(distinct (= z' (div x y)) (and (or p q) (> z' 5)))",
    "equivalence": "(= (= z' (div x y)) (not (and (or p q) (> z' 5))))",
    "ite": "(ite (= z' (div x y)) (= x' x) (and (or p q) (> z' 5)))",
}

models = {
    "bvsrem-reachable": (remainder.replace("{init}", "#x0"), "sat"),
    "bvsrem-unreachable": (remainder.replace("{init}", "#x5"), "unsat"),
    "bvudiv-by-zero": (division("bvudiv", "#xf", "="), "sat"),
    "bvudiv-by-zero-unreachable": (division("bvudiv", "#xf", "distinct"), "unsat"),
    "bvsdiv-by-zero-unreachable": (division("bvsdiv", "#xf", "distinct"), "unsat"),
    "bvurem-by-zero-unreachable": (division("bvurem", "#x5", "distinct"), "unsat"),
    "bvsrem-by-zero-unreachable": (division("bvsrem", "#x5", "distinct"), "unsat"),
} | {
    f"undecided-{name}-{answer}": (undecided(step, bad), answer)
    for name, step in undecided_steps.items()
    for bad, answer in ((5, "sat"), (3, "unsat"))
}


@pytest.mark.parametrize("name", models)
def test_ic3qe_answers(tmp_path, name):
    model, answer = models[name]
    path = tmp_path / "model.moxi"
    path.write_text(model)
    res = run_kmoxi_process(path, "--enable", "IC3QE", timeout=60)
    out = res.stdout + res.stderr
    assert "Assertion failed" not in out, out
    assert "Runtime error" not in out, out
    assert "Runtime failure" not in out, out
    assert query_answer(out) == answer, out
