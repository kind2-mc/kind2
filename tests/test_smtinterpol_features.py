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
import subprocess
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


# The width of the argument of the conversion is that of a bound variable
quantified_conversions = """
node N (x: int8) returns (ok: bool);
let
  ok = true;
  check "one" forall (i: int8) int(i) >= -128;
  check "order" forall (i: int8; j: int16) int(i) <= 127 and int(j) <= 32767;
  check "free" forall (i: int8) i = x => int(i) = int(x);
tel
"""

# IC3IA settles it without interpolants
no_refinement = """
node N (r: uint8) returns (x: uint8);
let
  x = r;
  check "same" x = r;
tel
"""

# The property and an interpolant have different operators for the conversion,
# which SMTInterpol has one name for
two_operators = """
(define-node N ((x (_ BitVec 8)) (y (_ BitVec 8)) (r Bool :input)
                (i Bool :init-flag))
  (init (and (= x (_ bv0 8)) (= y (_ bv0 8)) i))
  (trans (and (not (prime i)) (= (prime y) x)
    (= (prime x) (ite (or (prime r) (bvuge x (_ bv9 8)))
                      (_ bv0 8) (bvadd x (_ bv1 8))))))
  (props ((p (<= (ubv_to_int y) 9))))
)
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
        (
            quantified_conversions,
            dict.fromkeys(["one", "order", "free"], "valid"),
        ),
    ],
    ids=[
        "datatype",
        "conversions",
        "abstract-type",
        "repeated-values",
        "quantified-conversions",
    ],
)
def test_main_solver(tmp_path, model, expected):
    answers, logs, out = run(tmp_path, model, main_solver)
    assert answers == expected, out
    assert no_failures(logs), out


both_solvers = ic3ia + ["SMTInterpol", "--smt_solver", "SMTInterpol"]


@requires_smtinterpol
def test_both_solvers(tmp_path):
    """SMTInterpol gives the values of the predicates over the conversions,
    whose names depend on its version"""
    answers, logs, out = run(tmp_path, machine_integers, both_solvers)
    assert answers == {"never": "valid", "small": "falsifiable"}, out
    assert no_failures(logs), out


@requires_smtinterpol
def test_two_operators(tmp_path):
    # The JSON output does not support native input
    path = tmp_path / "model.kind2"
    path.write_text(two_operators)
    args = [arg for pair in common_args.items() for arg in pair]
    proc = run_kind2([kind2_bin, "--color", "false", *args, *both_solvers, str(path)])
    out = proc.stdout.decode() + proc.stderr.decode()
    assert "p: valid" in out, out
    assert "<Error>" not in out, out


@requires_smtinterpol
@pytest.mark.parametrize(
    "solver, binary",
    [("Yices2", "yices-smt2"), ("Bitwuzla", "bitwuzla"), ("MathSAT", "mathsat")],
)
def test_main_solver_without_integers(tmp_path, solver, binary):
    """The interpolants are over integers, which these solvers do not take
    with machine integers. They are only needed for a refinement."""
    if shutil.which(binary) is None:
        pytest.skip(f"{binary} is not installed")
    options = ic3ia + ["SMTInterpol", "--smt_solver", solver]
    answers, logs, out = run(tmp_path, no_refinement, options)
    assert answers == {"same": "valid"}, out
    assert no_failures(logs), out

    answers, logs, out = run(tmp_path, machine_integers, options)
    assert answers["never"] == "unknown", out
    assert no_failures(logs), out
    assert any(
        "disabled for property never" in msg
        and "Use Z3, cvc5 or SMTInterpol as the main solver" in msg
        for msg in logs.get("warn", [])
    ), out


@requires_smtinterpol
@pytest.mark.skipif(shutil.which("z3") is None, reason="z3 is not installed")
@pytest.mark.parametrize("option", ["--certif", "--ivc"])
def test_invariants_over_integers(tmp_path, option):
    """The invariants are over integers, and the system is not: the solvers
    that replay them need a logic with both"""
    # Without the property that does not hold
    model = machine_integers.replace('check "small" x <= (uint8 5);', "")
    answers, logs, out = run(
        tmp_path,
        model,
        ic3ia
        + ["SMTInterpol", "--smt_solver", "Z3", option, "true"]
        + ["--output_dir", str(tmp_path / "out")],
    )
    assert answers == {"never": "valid"}, out
    assert no_failures(logs), out
    assert "does not support integers" not in out
    if option == "--certif":
        checkers = list((tmp_path / "out").rglob("certificate_checker"))
        assert len(checkers) == 1, out
        if sys.platform != "win32":
            proc = subprocess.run(
                ["sh", str(checkers[0]), "z3"], capture_output=True, text=True
            )
            results = [
                line
                for line in proc.stdout.splitlines()
                if not line.startswith("Checking")
            ]
            assert results == ["unsat"] * 3, proc.stdout + proc.stderr


@requires_smtinterpol
def test_output_of_jvm(tmp_path, monkeypatch):
    """The JVM prints the options of this variable before the version"""
    monkeypatch.setenv("JAVA_TOOL_OPTIONS", "-Xmx1g")
    answers, logs, out = run(tmp_path, machine_integers, ic3ia + ["SMTInterpol"])
    assert answers == {"never": "valid", "small": "falsifiable"}, out
    assert no_failures(logs), out


@requires_smtinterpol
@pytest.mark.skipif(shutil.which("cvc5") is None, reason="cvc5 is not installed")
@pytest.mark.skipif(sys.platform == "win32", reason="replaces cvc5 by a script")
def test_former_main_solver(tmp_path):
    """A former cvc5 only knows the former names of the conversions, which the
    current one also takes"""
    cvc5 = tmp_path / "cvc5"
    cvc5.write_text(
        "#!/bin/sh\n"
        'case "$*" in\n'
        '  *--version*) echo "This is cvc5 version 1.0.3";;\n'
        f'  *) exec "{shutil.which("cvc5")}" "$@";;\n'
        "esac\n"
    )
    cvc5.chmod(cvc5.stat().st_mode | stat.S_IXUSR)
    answers, logs, out = run(
        tmp_path,
        machine_integers,
        ic3ia
        + ["SMTInterpol", "--smt_solver", "cvc5", "--cvc5_bin", str(cvc5)]
        + ["--smt_trace", "true", "--output_dir", str(tmp_path / "out")],
    )
    assert answers == {"never": "valid", "small": "falsifiable"}, out
    assert no_failures(logs), out
    traces = [
        "\n".join(
            line
            for line in path.read_text().splitlines()
            if not line.startswith(";")
        )
        for path in (tmp_path / "out").rglob("*.smt2")
    ]
    queries = [text for text in traces if "check-sat-assuming" in text]
    assert queries, out
    assert any("int2bv" in text for text in queries)
    for text in queries:
        assert "int_to_bv" not in text and "ubv_to_int" not in text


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
