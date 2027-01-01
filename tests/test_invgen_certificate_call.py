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


@pytest.mark.skipif(z3 is None, reason="needs Z3")
@pytest.mark.skipif(
    sys.platform == "win32", reason="the certificate checker is a shell script"
)
@pytest.mark.parametrize("engine", ["INVGEN", "INVGENOS"])
@pytest.mark.parametrize(
    "call", [when, restart, nested], ids=["when", "restart", "nested"]
)
@pytest.mark.parametrize("sub", [counter, initial], ids=["counter", "initial"])
def test_certificate_of_call(tmp_path, sub, call, engine):
    path = tmp_path / "model.luce"
    path.write_text(sub + call)
    out_dir = tmp_path / "out"
    args = common_args | {
        "--enable": engine,
        "--certif": "true",
        "--output_dir": str(out_dir),
    }
    arg_list = [arg for pair in args.items() for arg in pair]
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
