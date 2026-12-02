"""Kind 2 determines the version of the solver by running the binary given
with --<solver>_bin through a shell. The path was not quoted, so a path with a
space failed the version check: with cvc5 the run ended with exit code 5, and
with Z3 a warning was printed.

Each test runs the installed solver from a directory whose name has a space
(and other characters special to the shell) and expects the property to be
proved, with no warning about the version.
"""

import os
import shutil
import subprocess
import sys

import pytest

from conftest import common_args, kind2_bin, run_timeout

model = """
node main (x: int) returns (y: int);
let
  y = if x > 0 then x else -x;
  check y >= 0;
tel
"""


@pytest.mark.skipif(
    sys.platform == "win32", reason="needs symbolic links to the solver"
)
@pytest.mark.parametrize(
    "solver, executable",
    [("cvc5", "cvc5"), ("Z3", "z3"), ("Yices2", "yices-smt2")],
)
def test_solver_path_with_space(tmp_path, solver, executable):
    installed = shutil.which(executable)
    if installed is None:
        pytest.skip(f"needs {executable}")
    directory = tmp_path / "my solver's tools"
    directory.mkdir()
    binary = directory / executable
    os.symlink(installed, binary)
    path = tmp_path / "model.lus"
    path.write_text(model)
    flag = {"cvc5": "--cvc5_bin", "Z3": "--z3_bin", "Yices2": "--yices2_bin"}
    args = common_args | {"--timeout": "20"}
    arg_list = [arg for pair in args.items() for arg in pair]
    run = subprocess.run(
        [
            kind2_bin,
            *arg_list,
            "--smt_solver",
            solver,
            flag[solver],
            str(binary),
            str(path),
        ],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    assert run.returncode == 0, run.stdout + run.stderr
    assert "Couldn't determine" not in run.stdout, run.stdout
    assert "valid" in run.stdout, run.stdout
