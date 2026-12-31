"""IC3QE evaluates a division by zero as the solver does.

SMT-LIB does not specify the value of a division by zero, so the solver takes
any value in a model. IC3QE evaluates formulas in the models of the solver, and
took zero for integers, and an infinite or an undefined value for reals. It
generalized and propagated clauses with these values, and did not terminate on
some systems. It now reads the values of the divisions with the model.

The models of the solver now have the values of the divisions by zero, and the
evaluation takes them. IC3QE alone is run.
"""

import pytest

from conftest import common_args, kind2_bin, run_kind2


# z is increased up to a bound given by the quotient, and then reset, so it is
# never 7. The divisor is 1 in every reachable state: only the states IC3QE
# considers in between have a division by zero.
def model(ty, condition):
    zero, one, five, seven = (
        ("0", "1", "5", "7") if ty == "int" else ("0.0", "1.0", "5.0", "7.0"))
    condition = condition.format(one=one, five=five)
    return f"""
node main () returns (z: {ty});
var x, y: {ty};
let
  x = {five} -> pre x;
  y = {one} -> pre y;
  z = {zero} -> if {condition} then pre z + {one} else {zero};
  check "prop" z <> {seven};
tel
"""


# The divisor is zero in every state. The quotient is the same for the same
# dividend.
def same_quotient(divisor):
    return f"""
node main (x: real) returns (d: real);
var n: int;
let
  n = 0 -> if pre n < 2 then pre n + 1 else 2;
  d = x / {divisor};
  check "prop"
    n < 2 or (true -> pre (true -> (x = pre x => d = pre d)));
tel
"""

# The quotient can be 7, which the evaluation must agree with
any_quotient = """
node main () returns (d: int);
var n, x, y: int;
let
  n = 0 -> if pre n < 3 then pre n + 1 else 3;
  x = 5;
  y = 0;
  d = x div y;
  check "prop" not (n = 3 and d = 7);
tel
"""

# The divisor is a division by zero itself, which can be zero
any_nested_quotient = """
node main () returns (d: real);
var n: int; x: real;
let
  n = 0 -> if pre n < 3 then pre n + 1 else 3;
  x = 5.0;
  d = x / (1.0 / 0.0);
  check "prop" not (n = 3 and d = 7.0);
tel
"""

# The dividend changes in each step: the generalization substitutes the
# definition of x in the quotient, and the clauses have divisions that the
# system does not have, such as 0 div y.
new_divisions = """
node main () returns (z: int);
var x, y: int;
let
  x = 0 -> if pre x < 2 then pre x + 1 else 0;
  y = 1 -> pre y;
  z = 0 -> if (x div y) > pre z then pre z + 1 else 0;
  check "prop" z <> 4;
tel
"""

cases = {
    # The dividend is zero, too
    "int-zero-dividend": (
        model("int", "((pre x - {five}) div pre y) > pre z - {one}"), "impl"),
    "real": (model("real", "(pre x / pre y) > pre z"), "cooper"),
    "real-zero-dividend": (
        model("real", "((pre x - {five}) / pre y) > pre z - {one}"), "cooper"),
    "int-new-divisions-impl": (new_divisions, "impl"),
    "int-new-divisions-cooper": (new_divisions, "cooper"),
}

# IC3QE needs to eliminate x from `x / 0.0 = d`, which has no equivalent
# formula without quantifiers: the value of the division is unspecified. Z3
# returned a wrong one before 5.4.2, with which IC3QE proved the property. It
# now keeps the quantifier, and IC3QE stops.
not_eliminable_cases = {
    "real-same-quotient": same_quotient("0.0"),
    "real-nested-divisor": same_quotient("(1.0 / 0.0)"),
}


def run(tmp_path, source, qe_method):
    path = tmp_path / "model.luce"
    path.write_text(source)
    args = common_args | {"--timeout": "30", "--qe_method": qe_method}
    arg_list = [arg for pair in args.items() for arg in pair]
    res = run_kind2([kind2_bin, *arg_list, "--enable", "IC3QE", path])
    return (res.stdout + res.stderr).decode("utf-8")


@pytest.mark.parametrize("case", cases, ids=cases)
def test_proved(tmp_path, case):
    out = run(tmp_path, *cases[case])
    assert "Property prop is valid by property directed reachability (QE)" \
        in out, out


@pytest.mark.parametrize("case", not_eliminable_cases)
def test_proved_or_stopped(tmp_path, case):
    out = run(tmp_path, not_eliminable_cases[case], "cooper")
    assert (
        "Property prop is valid by property directed reachability (QE)" in out
        or "Shutting down IC3QE: QE failed during generalization step" in out
    ), out
    assert "Property prop is invalid" not in out, out


@pytest.mark.parametrize("qe_method", ["cooper", "impl"])
@pytest.mark.parametrize(
    "source", [any_quotient, any_nested_quotient], ids=["int", "nested"])
def test_disproved(tmp_path, source, qe_method):
    out = run(tmp_path, source, qe_method)
    assert "Property prop is invalid by property directed reachability (QE)" \
        in out, out
