"""IC3QE stops checking clauses if a model does not tell which ones fail.

To propagate clauses to the next frame, and to find inductive ones, IC3QE
checks them together. If the check fails, it evaluates them in the model of the
solver, drops those that are false, and checks the others again. The evaluation
takes an integer division by zero as zero, but the solver any value, so all
clauses could be true in the evaluation: none was dropped, and IC3QE repeated
the same check forever.

Each model is checked with IC3QE alone, and the divisor is 1 in every reachable
state: only the states IC3QE considers in between have a division by zero.
"""

import pytest

from conftest import common_args, kind2_bin, run_kind2


# z is increased while it is less than the quotient, 5, so it is never 7. IC3QE
# repeats the checks for propagation and for inductive clauses
equation = """
node main () returns (z: int);
var x, y: int;
let
  x = 5 -> pre x;
  y = 1 -> pre y;
  z = 0 -> if (pre x div pre y) > pre z + 1 then pre z + 1 else pre z;
  check "prop" z <> 7;
tel
"""


def model(step, bad):
    return f"""
node main (z: int) returns (ok: bool);
var x, y: int;
let
  x = 5 -> pre x;
  y = 1 -> pre y;
  assert z = 0 -> {step};
  ok = z <> {bad};
  check "prop" ok;
tel
"""


# The same with a constraint on z: only the check for propagation is repeated
propagation = model("z = pre z + 1 and (pre x div pre y) > z", 7)

# Only the check for inductive clauses is repeated. z may be increased in every
# step, so it may be 7
inductiveness = model(
    "((z = pre x mod pre y => z = pre x div pre y)"
    " => (z = pre z + 1 or z = pre z))", 7)

cases = {
    "equation": (equation, "cooper", "valid"),
    "propagation": (propagation, "cooper", "valid"),
    "inductiveness": (inductiveness, "impl2", "invalid"),
}


@pytest.mark.parametrize("case", cases, ids=cases)
def test_answers(tmp_path, case):
    source, qe_method, answer = cases[case]
    path = tmp_path / "model.luce"
    path.write_text(source)
    args = common_args | {"--timeout": "30", "--qe_method": qe_method}
    arg_list = [arg for pair in args.items() for arg in pair]
    res = run_kind2([kind2_bin, *arg_list, "--enable", "IC3QE", path])
    out = (res.stdout + res.stderr).decode("utf-8")
    assert f"Property prop is {answer} by property directed reachability (QE)" \
        in out, out
