"""A falsified termination check calls for a refinement only if it may.

A termination check is stated over the arguments of a recursive call, which
the contract of the called function does not constrain. A counterexample to
it may still rely on the contract of another recursive function the
arguments depend on, abstracted in the analysis: the caller is then refined,
which may rule it out. When the check is shown genuine, no refinement can,
and the function is analyzed only once.

In both models H is abstracted by its contract r >= 0 in the analysis of F.
In the first, F(n) calls F(n) itself, which the check falsifies whatever H
returns. In the second, F(n) calls F(n - H(n)): H always returns 1, but its
contract allows 0, and the counterexample relies on it.
"""

import json
import subprocess

import pytest

from conftest import common_args, kind2_bin, run_timeout

h = """
function rec H (n: int) returns (r: int);
(*@contract
  guarantee "H_nonneg" r >= 0;
  decreases n;
*)
let
  r = when n <= 0 then 1 else H(n - 1);
tel
"""

f = """
function rec F (n: int) returns (r: int);
(*@contract
  guarantee "F_true" true;
  decreases n;
*)
let
  r = when n <= 0 then H(n) else {};
tel
"""


def analyses_of_f(tmp_path, call):
    path = tmp_path / "rec_termination_check_refinement.luce"
    path.write_text(h + f.format(call))
    args = common_args | {
        "--lus_main": "F",
        "--compositional": "true",
        "--modular": "true",
        "--rec_learn_values": "false",
        "--timeout": "120",
    }
    arg_list = [arg for pair in args.items() for arg in pair]
    proc = subprocess.run(
        [kind2_bin, "-json", *arg_list, str(path)],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    return [
        obj
        for obj in json.loads(proc.stdout)
        if obj.get("objectType") == "analysisStart" and obj["top"] == "F"
    ]


@pytest.mark.parametrize(
    "call, refined",
    [("F(n) + H(n)", False), ("F(n - H(n))", True)],
)
def test_refinement_of_termination_check(tmp_path, call, refined):
    analyses = analyses_of_f(tmp_path, call)
    assert (len(analyses) > 1) == refined, len(analyses)
