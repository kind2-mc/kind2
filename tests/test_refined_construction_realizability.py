"""A carrier constant is not a declaration the user wrote.

A record or constructor expression whose field types carry a refinement is
checked where a constant expression is expected by declaring a constant of its
type. The analyses of that constant are reported under the name of the
declaration it comes from, so that the user recognizes them. A realizability
verdict, though, states something of the declaration itself: the type of the
carrier is the construction's, not the one the user declared, and its
realizability is reported of that type on its own.
"""

import json
import subprocess

import pytest

from conftest import common_args, contractck_args, kind2_bin, run_timeout

# The type of the construction is empty, so the carrier's type is unrealizable
# while the constant the user declared is an int
model = """
type R = struct { f: subtype { w: int | w >= 100 and w <= 0 } };

const K: int = (R { f = 200 }).f;

node N(x: int) returns (y: int);
let
  y = x + K;
tel
"""


# The carrier lands in the locals of the node, where it would otherwise become
# an output of the node's contract and make it unrealizable
local_model = """
type R = struct { f: subtype { w: int | w >= 100 and w <= 0 } };

node N(x: int) returns (y: int);
const K: int = (R { f = 200 }).f;
let
  y = x + K;
tel
"""


def realizability_checks(tmp_path, model):
    path = tmp_path / "refined_construction.luce"
    path.write_text(model)
    args = common_args | contractck_args | {"--timeout": "60"}
    arg_list = [arg for pair in args.items() for arg in pair]
    proc = subprocess.run(
        [kind2_bin, "-json", *arg_list, str(path)],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    objs = json.loads(proc.stdout)
    # What each realizability check was of, in the order they were reported
    checked = []
    analysis = None
    for obj in objs:
        if obj.get("objectType") == "analysisStart":
            analysis = (obj["top"], obj["context"])
        elif obj.get("objectType") == "realizabilityCheck":
            checked.append((analysis, obj["result"]))
    return checked


def test_a_node_local_carrier_leaves_the_contract_realizable(tmp_path):
    checked = realizability_checks(tmp_path, local_model)
    assert (("R", "type"), "unrealizable") in checked, checked
    assert (("N", "contract"), "realizable") in checked, checked


def test_no_realizability_verdict_of_a_user_constant(tmp_path):
    path = tmp_path / "refined_construction.luce"
    path.write_text(model)
    args = common_args | contractck_args | {"--timeout": "60"}
    arg_list = [arg for pair in args.items() for arg in pair]
    proc = subprocess.run(
        [kind2_bin, "-json", *arg_list, str(path)],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    objs = json.loads(proc.stdout)
    # What each realizability check was of, in the order they were reported
    checked = []
    analysis = None
    for obj in objs:
        if obj.get("objectType") == "analysisStart":
            analysis = (obj["top"], obj["context"])
        elif obj.get("objectType") == "realizabilityCheck":
            checked.append((analysis, obj["result"]))
    assert (("R", "type"), "unrealizable") in checked, checked
    assert [c for c in checked if c[0][0] == "K"] == [], checked
