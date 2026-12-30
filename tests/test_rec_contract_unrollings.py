"""The number of unrollings a recursive function's contract is proved with.

In the analysis of a recursive function itself, when its contract abstracts
its recursive calls (in a compositional analysis, or for an opaque function),
the contract is the induction hypothesis of the proof of the contract. The
body is unrolled once by default, and --rec_contract_unrollings sets how many
times.

Alt alternates 0 and 1, so its guarantee r >= 0 holds; but assuming it one
level down allows Alt(n - 1) = 2, and then Alt(n) = -1. Two levels down,
Alt(n) = 1 - (1 - Alt(n - 2)) = Alt(n - 2), and the guarantee follows.
"""

import json
import subprocess

import pytest

from conftest import common_args, kind2_bin, run_timeout

model = """
function rec Alt (n: int) returns (r: int);
(*@contract
  assume n >= 0;
  guarantee "nonneg" r >= 0;
  decreases n;
*)
let
  r = when n = 0 then 0 else 1 - Alt(n - 1);
tel
"""


def answer(tmp_path, extra):
    path = tmp_path / "rec_contract_unrollings.luce"
    path.write_text(model)
    args = common_args | {
        "--compositional": "true",
        "--modular": "true",
        "--timeout": "60",
    } | extra
    arg_list = [arg for pair in args.items() for arg in pair]
    proc = subprocess.run(
        [kind2_bin, "-json", *arg_list, str(path)],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    answers = {
        obj["name"]: obj["answer"]["value"]
        for obj in json.loads(proc.stdout)
        if obj.get("objectType") == "property"
    }
    return proc.returncode, answers


def test_one_unrolling_does_not_prove_it(tmp_path):
    _, answers = answer(tmp_path, {})
    assert answers["nonneg"] != "valid", answers


def test_two_unrollings_prove_it(tmp_path):
    code, answers = answer(tmp_path, {"--rec_contract_unrollings": "2"})
    assert answers["nonneg"] == "valid", answers
    assert code == 0, answers


def test_the_number_must_be_positive(tmp_path):
    path = tmp_path / "rec_contract_unrollings.luce"
    path.write_text(model)
    proc = subprocess.run(
        [kind2_bin, "--rec_contract_unrollings", "0", str(path)],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    assert proc.returncode != 0
    assert "--rec_contract_unrollings" in proc.stdout + proc.stderr


# F and G alternate 0 and 1 between them, as Alt does alone: assuming the
# guarantee of G one level down allows G(n - 1) = 2, and then F(n) = -1.
# The contract of G is the induction hypothesis of the proof of the contract
# of F, the main system, as G is in its recursive group, whether or not the
# analysis is modular: with one unrolling, the counterexample is not
# genuine, and the guarantee is left unknown rather than falsified.
mutual_model = """
function rec F (n: int) returns (r: int);
(*@contract
  guarantee "F_nonneg" r >= 0;
  decreases n;
*)
let
  r = when n <= 0 then 0 else 1 - G(n - 1);
tel

function rec G (n: int) returns (r: int);
(*@contract
  guarantee "G_nonneg" r >= 0;
  decreases n;
*)
let
  r = when n <= 0 then 0 else 1 - F(n - 1);
tel
"""


@pytest.mark.parametrize("modular", ["false", "true"])
def test_mutual_recursion_left_unknown(tmp_path, modular):
    path = tmp_path / "rec_contract_unrollings_mutual.luce"
    path.write_text(mutual_model)
    args = common_args | {
        "--lus_main": "F",
        "--compositional": "true",
        "--modular": modular,
        "--timeout": "60",
    }
    arg_list = [arg for pair in args.items() for arg in pair]
    proc = subprocess.run(
        [kind2_bin, "-json", *arg_list, str(path)],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    answers = [
        obj["answer"]["value"]
        for obj in json.loads(proc.stdout)
        if obj.get("objectType") == "property" and obj["name"] == "F_nonneg"
    ]
    assert answers and "falsifiable" not in answers, answers
