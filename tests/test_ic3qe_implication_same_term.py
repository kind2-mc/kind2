"""IC3QE extracts the right literal from an implication of a term by itself.

To generalize a counterexample, IC3QE chooses a false premise or the true
conclusion of an implication. It recognized the conclusion by comparing the
terms only, so a false premise that is the same term as the conclusion was
taken to be true. The cube was then contradictory and blocked no state, and
IC3QE found the same counterexample forever.
"""

import pytest

from conftest import common_args, kind2_bin, run_kind2


# The condition is always true, and n is at most 3
def model(bad):
    return f"""
node main () returns (z: int);
var p: bool; n: int;
let
  p = false -> pre p;
  n = 0 -> if pre n < 3 then pre n + 1 else pre n;
  z = 0 -> if pre p => pre p then pre n else 0;
  check "prop" z <> {bad};
tel
"""


cases = {
    "valid": (model(7), "valid"),
    "invalid": (model(2), "invalid"),
}


@pytest.mark.parametrize("case", cases, ids=cases)
def test_answers(tmp_path, case):
    source, answer = cases[case]
    path = tmp_path / "model.luce"
    path.write_text(source)
    args = common_args | {"--timeout": "30"}
    arg_list = [arg for pair in args.items() for arg in pair]
    res = run_kind2([kind2_bin, *arg_list, "--enable", "IC3QE", path])
    out = (res.stdout + res.stderr).decode("utf-8")
    assert f"Property prop is {answer} by property directed reachability (QE)" \
        in out, out
