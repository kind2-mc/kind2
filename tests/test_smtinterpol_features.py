"""SMTInterpol takes algebraic datatypes, machine integers and abstract types,
as the main solver and as the interpolating solver of IC3IA.

Kind 2 used to refuse the first two, which former versions of SMTInterpol did
not support, and declared abstract types in logics in which SMTInterpol refuses
them (#1970).
"""

import json
import os
import shutil
import stat
import sys

import pytest

from conftest import (
    common_args,
    kind2_bin,
    requires_smtinterpol,
    run_kind2,
)

# Kind 2 gives a datatype to the solver only if it is recursive. The properties
# need a refinement of the abstraction, hence interpolants over the datatype.
datatype = """
datatype List = Cons (head: int, tail: List) | Nil;
node N (x: int) returns (l: List; c: int);
let
  c = 1 -> if pre c > 20 then 1 else pre c + 2;
  l = Nil -> Cons(c, pre l);
  check "head" match l with | Nil : true | Cons(h, t) : h >= 1 end;
  check "small" match l with | Nil : true | Cons(h, t) : h <= 5 end;
tel
"""

# The interpolants are over the values of the machine integers as integers,
# which the system does not have
machine_integers = """
node N (reset: bool) returns (x: uint8; seen: bool);
let
  x = (uint8 0) -> if reset or pre x >= (uint8 9) then (uint8 0)
                   else pre x + (uint8 3);
  seen = false -> pre seen or pre x = (uint8 50);
  check "never" not seen;
  check "small" x <= (uint8 5);
tel
"""

# SMTInterpol does not have the operator for the signed conversion in all its
# versions. The one of 64 bits needs 2^64, which is not an OCaml integer.
conversions = """
node N (x: int8; y: int64; z: uint8; n: int)
returns (i, j, k: int; m: int8; p: uint8);
let
  i = int(x);
  j = int(y);
  k = int(z);
  m = int8(n);
  p = uint8(n);
  check "signed8" (x < (int8 0)) = (i < 0);
  check "signed64" (y < (int64 0)) = (j < 0);
  check "minus1" (y = (int64 -1)) = (j = -1);
  check "unsigned" k >= 0 and k <= 255;
  check "back" n = -3 => int(m) = -3 and int(p) = 253;
tel
"""

abstract_type = """
type T;
node N (x: T; a: int) returns (y: T; c: int);
let
  y = x -> pre y;
  c = 0 -> pre c + 1;
  check "count" c >= 0;
  check "constant" y = (x -> pre y);
tel
"""

# The counterexample has the value of the division by zero, whose query has
# the same constant several times
repeated_values = """
node N (a: int) returns (x, y: int);
let
  x = a div 0;
  y = 0 div 0;
  check "same" x = y;
tel
"""


def run(tmp_path, model, options, env=None):
    """The answers, the messages by level and the output of a run"""
    path = tmp_path / "model.luce"
    path.write_text(model)
    args = [arg for pair in common_args.items() for arg in pair]
    old_path = os.environ["PATH"]
    try:
        if env:
            os.environ["PATH"] = str(env) + os.pathsep + old_path
        proc = run_kind2([kind2_bin, "-json", *args, *options, str(path)])
    finally:
        os.environ["PATH"] = old_path
    objs = json.loads(proc.stdout)
    answers = {
        obj["name"]: obj["answer"]["value"]
        for obj in objs
        if obj.get("objectType") == "property"
    }
    logs = {}
    for obj in objs:
        if obj.get("objectType") == "log":
            logs.setdefault(obj["level"], []).append(obj["value"])
    return answers, logs, proc.stdout.decode() + proc.stderr.decode()


ic3ia = ["--enable", "IC3IA", "--smt_itp_solver"]
main_solver = ["--enable", "BMC", "--enable", "IND", "--smt_solver", "SMTInterpol"]


def no_failures(logs):
    return logs.get("error", []) == [] and logs.get("fatal", []) == []


@requires_smtinterpol
@pytest.mark.parametrize(
    "model, expected",
    [
        (datatype, {"head": "valid", "small": "falsifiable"}),
        (machine_integers, {"never": "valid", "small": "falsifiable"}),
        (abstract_type, {"count": "valid", "constant": "valid"}),
    ],
    ids=["datatype", "machine-integers", "abstract-type"],
)
def test_ic3ia(tmp_path, model, expected):
    answers, logs, out = run(tmp_path, model, ic3ia + ["SMTInterpol"])
    assert answers == expected, out
    assert no_failures(logs), out


@requires_smtinterpol
@pytest.mark.parametrize(
    "model, expected",
    [
        (datatype, {"head": "valid", "small": "falsifiable"}),
        (
            conversions,
            dict.fromkeys(
                ["signed8", "signed64", "minus1", "unsigned", "back"], "valid"
            ),
        ),
        (abstract_type, {"count": "valid", "constant": "valid"}),
        (repeated_values, {"same": "falsifiable"}),
    ],
    ids=["datatype", "conversions", "abstract-type", "repeated-values"],
)
def test_main_solver(tmp_path, model, expected):
    answers, logs, out = run(tmp_path, model, main_solver)
    assert answers == expected, out
    assert no_failures(logs), out


@pytest.mark.skipif(shutil.which("z3") is None, reason="z3 is not installed")
def test_datatype_advice(tmp_path):
    """The other interpolating solvers decline datatypes, once per property,
    and send the user to SMTInterpol"""
    answers, logs, out = run(tmp_path, datatype, ic3ia + ["Z3qe"])
    assert set(answers.values()) == {"unknown"}, out
    assert no_failures(logs), out
    declines = [msg for msg in logs.get("warn", []) if "disabled for" in msg]
    assert sorted(declines) == [
        f"IC3IA (Z3qe) disabled for property {name}: algebraic datatypes are "
        "not supported. Use SMTInterpol instead."
        for name in ["head", "small"]
    ], out


@requires_smtinterpol
@pytest.mark.skipif(sys.platform == "win32", reason="replaces java by a script")
def test_former_version(tmp_path):
    """A version without machine integers is declined with the version to use,
    only if a refinement is needed"""
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    java = bin_dir / "java"
    java.write_text(
        "#!/bin/sh\n"
        'case "$*" in\n'
        '  *-version*) echo "SMTInterpol 2.5-1274-g04ecb6c0" >&2;;\n'
        f'  *) exec "{shutil.which("java")}" "$@";;\n'
        "esac\n"
    )
    java.chmod(java.stat().st_mode | stat.S_IXUSR)
    answers, logs, out = run(
        tmp_path, machine_integers, ic3ia + ["SMTInterpol"], env=bin_dir
    )
    assert answers["never"] == "unknown", out
    assert no_failures(logs), out
    assert any(
        "disabled for property never: this version of SMTInterpol does not "
        "support machine integers" in msg
        and "2.5-1388 or later" in msg
        for msg in logs.get("warn", [])
    ), out
