"""The certificate of a property that a two-state invariant generator proves
holds in the initial state.

The two-state generators do not check the initial state. The certificate of an
invariant is the conjunction of those found with it, and the others may be
false initially. They were not guarded, so the base case of the certificate
failed.
"""

import json
import shutil
import subprocess
import sys

import pytest

from conftest import common_args, kind2_bin, run_kind2, run_timeout

# `x < 3` is false initially, and is found with the properties
node = """
node sub(a: bool) returns (x: int);
let
  x = 5 -> if pre x = 5 then 1 else if pre x < 3 then pre x else -7;
  check "P1" x > 0;
  check "P2" true -> x < 3;
  check "P3" x < 3 or x = 5;
tel
"""

call = """
node main(a: bool) returns (y: int);
let
  y = sub(a);
tel
"""

z3 = shutil.which("z3")


@pytest.mark.skipif(z3 is None, reason="needs Z3")
@pytest.mark.skipif(
    sys.platform == "win32", reason="the certificate checker is a shell script"
)
@pytest.mark.parametrize("model", [node, node + call], ids=["top", "call"])
def test_certificate_holds_initially(tmp_path, model):
    path = tmp_path / "model.luce"
    path.write_text(model)
    out_dir = tmp_path / "out"
    # INVGEN alone: with INVGENOS, the properties may get its certificates
    args = common_args | {
        "--enable": "INVGEN",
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
    check = subprocess.run(
        ["sh", str(checker), "z3"],
        capture_output=True, text=True, timeout=run_timeout,
    )
    results = [
        line for line in check.stdout.splitlines()
        if not line.startswith("Checking")
    ]
    assert results and set(results) == {"unsat"}, check.stdout + check.stderr
