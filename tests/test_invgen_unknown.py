"""The invariant generators survive a solver that answers unknown.

Z3 may do so when a model has quantifiers. The generators then stopped with an
exception. Now they give up the candidates that are false in the tentative
model of the solver, and go on with the others. If there is no such candidate,
they cannot tell whether the candidates hold in the base case, and stop with a
warning.

Which queries Z3 cannot decide depends on its version, so a wrapper replaces
one of its answers with unknown.
"""

import json
import shutil
import subprocess
import sys

import pytest

from conftest import common_args, kind2_bin, run_timeout

model = """
node main(c: bool) returns (n: int);
let
  n = 0 -> if c then pre n + 1 else pre n;
  check "P1" n < 5;
  check "P2" n >= 0;
tel
"""

warning = "Invariant generation stops: the solver cannot tell"

z3 = shutil.which("z3")


def run(tmp_path, hidden_answer, engine, check_sat_assume):
    """The names of the valid properties and the number of warnings, once
    checked that no invariant generator failed and nothing was falsified"""
    path = tmp_path / "model.luce"
    path.write_text(model)
    wrapper = tmp_path / "z3"
    wrapper.write_text(
        "#!/bin/sh\n"
        f'case "$*" in *version*) exec "{z3}" "$@";; esac\n'
        f'"{z3}" "$@" | sed -u "s/^{hidden_answer}\\$/unknown/"\n'
    )
    wrapper.chmod(0o755)
    # Kind 2 stops at the timeout, as P1 is left undecided
    args = common_args | {"--timeout": "5"}
    proc = subprocess.run(
        [
            kind2_bin, "-json", *[a for pair in args.items() for a in pair],
            "--smt_solver", "Z3", "--z3_bin", str(wrapper),
            "--check_sat_assume", check_sat_assume,
            "--enable", engine, str(path),
        ],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    output = json.loads(proc.stdout)
    logs = [obj for obj in output if obj.get("objectType") == "log"]
    assert not any(
        "invariant generator" in str(obj.get("value"))
        for obj in logs
        if obj.get("level") in ("error", "fatal")
    ), proc.stdout
    answers = {
        obj["name"]: obj["answer"]["value"]
        for obj in output
        if obj.get("objectType") == "property"
    }
    assert "falsifiable" not in answers.values(), proc.stdout
    return (
        [name for name, answer in answers.items() if answer == "valid"],
        sum(warning in str(obj.get("value")) for obj in logs),
    )


pytestmark = [
    pytest.mark.skipif(z3 is None, reason="needs Z3"),
    pytest.mark.skipif(
        sys.platform == "win32", reason="needs a POSIX shell for the wrapper"
    ),
    pytest.mark.parametrize("check_sat_assume", ["true", "false"]),
    pytest.mark.parametrize("engine", ["INVGEN", "INVGENOS"]),
]


def test_tentative_model(tmp_path, engine, check_sat_assume):
    """Unknown instead of sat: the tentative models are enough to go on"""
    assert run(tmp_path, "sat", engine, check_sat_assume) == (["P2"], 0)


def test_no_model(tmp_path, engine, check_sat_assume):
    """Unknown instead of unsat: nothing can be proved"""
    assert run(tmp_path, "unsat", engine, check_sat_assume) == ([], 1)
