"""IC3QE keeps the frame when a clause of it subsumes a new blocking clause.

When the transition relation allows no step after the initial state, IC3QE
adds the empty clause, false, to a frame while it blocks a cube. A clause
found for another cube in the same frame is then subsumed. Adding it to the
frame failed with Invalid_argument("add"), and IC3QE stopped.
"""

import pytest

from conftest import common_args, kind2_bin, run_kind2


# The assumption allows no step after the initial state, where pre z is 0
model = """
node main (z: int) returns (q: bool);
(*@contract
  assume z = 0 -> (pre z >= 3 and (z = pre z or pre q));
*)
let
  q = false -> not pre q;
  check "prop" z <> 2;
tel
"""


@pytest.mark.parametrize("qe_method", ["cooper", "impl"])
def test_proved(tmp_path, qe_method):
    path = tmp_path / "model.luce"
    path.write_text(model)
    args = common_args | {"--timeout": "30"}
    arg_list = [arg for pair in args.items() for arg in pair]
    res = run_kind2([kind2_bin, *arg_list, "--enable", "IC3QE",
                     "--qe_method", qe_method, path])
    out = (res.stdout + res.stderr).decode("utf-8")
    assert "Property prop is valid by property directed reachability (QE)" \
        in out, out
