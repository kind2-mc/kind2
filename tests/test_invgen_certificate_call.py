"""The certificate of a property of a called node that an invariant generator
proves is inductive in the caller too.

The generators find the invariants in the called node, and the certificate is
then instantiated in the caller. If the call is in a branch of a `when`
expression, the node does not run at each step. The certificate was guarded
with the condition of the branch, and said nothing about the state that the
node keeps in the meantime, and in which it resumes. So it was not inductive,
and certification failed (#1966).
"""

import json
import shutil
import subprocess
import sys

import pytest

from conftest import common_args, kind2_bin, run_kind2, run_timeout

counter = """
node sub(a: bool) returns (x: int);
let
  x = 0 -> pre x + 1;
  check "P1" x >= 0;
tel
"""

# The initial state is not like the others, and the properties hold after it
# only together
initial = """
node sub(a: bool) returns (x: int);
let
  x = 5 -> if pre x = 5 then 1 else if pre x < 3 then pre x else -7;
  check "P1" x > 0;
  check "P2" true -> x < 3;
  check "P3" x < 3 or x = 5;
tel
"""

# The output is defined through a local variable: the definition relates the
# state variables also at the steps where the node does not run
local = """
node sub(a: bool) returns (x: int);
var z: int;
let
  z = 5 -> if pre z = 5 then 1 else if pre z < 3 then pre z else -7;
  x = z;
  check "P1" x > 0;
  check "P2" true -> x < 3;
  check "P3" x < 3 or x = 5;
tel
"""

# The same through a call, which is unconditional in the node
inner = """
node leaf(a: bool) returns (z: int);
let
  z = 5 -> if pre z = 5 then 1 else if pre z < 3 then pre z else -7;
tel

node sub(a: bool) returns (x: int);
let
  x = leaf(a);
  check "P1" x > 0;
  check "P2" true -> x < 3;
  check "P3" x < 3 or x = 5;
tel
"""

# The definition also depends on an input
input_dependent = """
node sub(a: bool) returns (x: int);
var z: int;
let
  z = 0 -> if pre z < 3 then pre z + 1 else 0;
  x = if a then z else z + 1;
  check "P1" x >= 0;
  check "P2" x <= 4;
tel
"""

when = """
node main(a: bool) returns (y: int);
let
  y = when a then sub(a) else 5;
tel
"""

restart = """
node main(a: bool) returns (y: int);
let
  y = restart sub(a) every a;
tel
"""

nested = """
node mid(a, b: bool) returns (y: int);
let
  y = when a then (restart sub(a) every b) else 5;
tel

node main(a, b, c: bool) returns (y: int);
let
  y = when c then mid(a, b) else 7;
tel
"""

z3 = shutil.which("z3")


def needs_checker(test):
    """Mark for the tests that run the certificate checker"""
    for mark in [
        pytest.mark.skipif(z3 is None, reason="needs Z3"),
        pytest.mark.skipif(
            sys.platform == "win32",
            reason="the certificate checker is a shell script",
        ),
    ]:
        test = mark(test)
    return test


def check_certificate(tmp_path, model, options):
    """Check that Kind 2 proves the properties of `model` with `options`, and
    that Z3 accepts the certificate."""
    path = tmp_path / "model.luce"
    path.write_text(model)
    out_dir = tmp_path / "out"
    args = common_args | {
        "--certif": "true",
        "--output_dir": str(out_dir),
    }
    arg_list = [arg for pair in args.items() for arg in pair] + options
    proc = run_kind2([kind2_bin, "-json", *arg_list, str(path)])
    answers = [
        obj["answer"]["value"]
        for obj in json.loads(proc.stdout)
        if obj.get("objectType") == "property"
    ]
    assert answers and set(answers) == {"valid"}, proc.stdout
    checker = out_dir / "certif" / "certificate_checker"
    assert checker.is_file(), proc.stdout
    check = subprocess.run(
        ["sh", str(checker), "z3"],
        capture_output=True, text=True, timeout=run_timeout,
    )
    results = [
        line for line in check.stdout.splitlines()
        if not line.startswith("Checking")
    ]
    assert results and set(results) == {"unsat"}, check.stdout + check.stderr


@needs_checker
@pytest.mark.parametrize("engine", ["INVGEN", "INVGENOS"])
@pytest.mark.parametrize(
    "call", [when, restart, nested], ids=["when", "restart", "nested"]
)
@pytest.mark.parametrize(
    "sub",
    [counter, initial, local, inner, input_dependent],
    ids=["counter", "initial", "local", "inner", "input"],
)
def test_certificate_of_call(tmp_path, sub, call, engine):
    check_certificate(tmp_path, sub + call, ["--enable", engine])


@needs_checker
@pytest.mark.parametrize(
    "call", ["", when, restart, nested], ids=["none", "when", "restart", "nested"]
)
@pytest.mark.parametrize("sub", [counter, initial], ids=["counter", "initial"])
def test_certificate_without_minimization(tmp_path, sub, call):
    """The certificate implies the properties in the initial state too. The
    guard for the conjuncts over two states, which INVGEN finds, was also on
    the properties (#1973)."""
    check_certificate(
        tmp_path, sub + call, ["--enable", "INVGEN", "--certif_mink", "no"]
    )


# The certificate is 1-inductive
shallow = """
node main(a: bool) returns (x: int);
let
  x = 5 -> if pre x = 5 then 1 else if pre x < 3 then pre x else -7;
  check "P1" x > 0;
  check "P2" true -> x < 3;
  check "P3" x < 3 or x = 5;
tel
"""

# The certificate of the call is an invariant to minimize, and "deep" is
# 7-inductive
deep = """
node sub(a: bool) returns (c: int);
let
  c = 0 -> if pre c >= 3 then 0 else pre c + 1;
  check "bound" c <= 3;
tel

node main(a, b: bool) returns (x, y: int);
let
  y = when a then (restart sub(a) every b) else 5;
  x = 0 -> if pre x >= 10 and pre x < 16 then pre x + 1 else 0;
  check "deep" x <> 16;
tel
"""


@needs_checker
@pytest.mark.parametrize("mink", ["fwd", "bwd", "dicho", "frontierdicho"])
@pytest.mark.parametrize(
    "model, options",
    [
        (shallow, ["--enable", "INVGENOS"]),
        (deep, ["--enable", "BMC", "--enable", "IND"]),
    ],
    ids=["shallow", "deep"],
)
def test_search_for_bound(tmp_path, model, options, mink):
    """Each search finds the bound of the certificate. The backward one
    started at 3, whatever the bound was (#1972)."""
    check_certificate(tmp_path, model, options + ["--certif_mink", mink])


# The restarted call is on an element of an array, so its definition selects
# from the array
array = """
node main(a: int^3; r: bool^3) returns (b: int^3);
let
  b = (restart (0 -> pre a[i]) every r[i] foreach i)^3;
  check "P1" r[1] => b[1] = 0;
tel
"""


@needs_checker
@pytest.mark.parametrize("mink", ["auto", "no"])
def test_certificate_with_array(tmp_path, mink):
    """The certificate can select from an array. Without the minimization it
    has all the invariants, and writing it failed."""
    check_certificate(
        tmp_path, array, ["--enable", "INVGENOS", "--certif_mink", mink]
    )


# The same condition for each element, and a property on the whole array: the
# invariant that the restarted call has by construction is quantified in the
# certificate
whole_array = """
node main(a: int^3; r: bool) returns (b: int^3);
let
  b = (restart (0 -> pre a[i]) every r foreach i)^3;
  check "P1" r => b = (0 foreach i)^3;
  check "P2" true -> (not r => b[0] = pre a[0]);
tel
"""


@needs_checker
def test_certificate_with_quantifier(tmp_path):
    """The minimization evaluates the invariants in a model, and failed if one
    had a quantifier."""
    check_certificate(tmp_path, whole_array, ["--enable", "INVGEN"])


# The function is unrolled further three times to prove R. The node calls
# another one, so its initial state constraint applies a symbol that is
# declared anew for each unrolling.
unrolled = """
function rec f(n: int) returns (r: int);
(*@contract
  decreases n;
*)
let
  r = if n <= 0 then 0 else 1 + f(n - 1);
tel

node leaf(a: bool) returns (w: int);
let
  w = 0 -> pre w + 1;
tel

node sub(a: bool) returns (x: int);
let
  x = leaf(a);
  check "P1" x >= 0;
tel

node main(a: bool) returns (y: int);
var c: int;
let
  y = sub(a);
  c = 0 -> pre c + 1;
  check "R" (c = 50) => f(3) = 3;
tel
"""


def test_carried_over(tmp_path):
    """A property of a called node that INVGEN proved stays proved when a
    recursive function is unrolled further. The certificate must not apply a
    symbol of the transition system, or it is dropped."""
    path = tmp_path / "model.luce"
    path.write_text(unrolled)
    # BMC refutes R at step 50 until the function is unrolled enough, which
    # leaves time to prove P1 before. R is then not decided: the run stops at
    # the timeout.
    args = common_args | {"--rec_unrollings": "5"}
    arg_list = [arg for pair in args.items() for arg in pair]
    arg_list += ["--enable", "INVGEN", "--enable", "BMC", "--timeout", "8"]
    proc = run_kind2([kind2_bin, "-json", *arg_list, str(path)])
    proofs = [
        obj
        for obj in json.loads(proc.stdout)
        if obj.get("objectType") == "property"
        and obj["name"].endswith("P1")
        and obj["answer"]["value"] == "valid"
    ]
    assert len(proofs) == 1, proc.stdout
