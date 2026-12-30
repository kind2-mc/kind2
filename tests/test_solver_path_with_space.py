"""Kind 2 determines the version of the solver by running the binary given
with --<solver>_bin through a shell. The path was not quoted, so a path with a
space failed the version check: with cvc5 the run ended with exit code 5, and
with Z3 a warning was printed.

Each test runs the installed solver from a directory whose name has a space
(and other characters special to the shell) and expects the property to be
proved, with no warning about the version.
"""

import os
import shlex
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
    path = tmp_path / "model.luce"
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
    # With a leading space, as "invalid" contains "valid"
    assert " is valid" in run.stdout, run.stdout


@pytest.mark.skipif(
    sys.platform == "win32", reason="needs symbolic links to the solver"
)
def test_proof_with_space_in_paths(tmp_path):
    """The proofs are produced by running cvc5 through a shell on each
    certificate, and the command line was not quoted either: with cvc5 or the
    output directory in a directory whose name has a space, no proof was
    produced."""
    installed = shutil.which("cvc5")
    if installed is None:
        pytest.skip("needs cvc5")
    directory = tmp_path / "my solver's tools"
    directory.mkdir()
    binary = directory / "cvc5"
    os.symlink(installed, binary)
    output_dir = directory / "output dir"
    path = directory / "model file.luce"
    path.write_text(model)
    args = common_args | {"--timeout": "60"}
    arg_list = [arg for pair in args.items() for arg in pair]
    run = subprocess.run(
        [
            kind2_bin,
            *arg_list,
            "--proof",
            "true",
            "--cvc5_bin",
            str(binary),
            "--output_dir",
            str(output_dir),
            str(path),
        ],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    assert run.returncode == 0, run.stdout + run.stderr
    proofs = list(output_dir.glob("proofs.*/kind_2_proof.cpc"))
    assert proofs, run.stdout + run.stderr
    assert all(proof.stat().st_size > 0 for proof in proofs), run.stdout


# JKind does not read `check`: the property is given as an annotation
certificate_model = """
node main (x: int) returns (ok: bool);
var y: int;
let
  y = if x > 0 then x else -x;
  ok = y >= 0;
  --%PROPERTY ok;
tel
"""


@pytest.mark.skipif(
    sys.platform == "win32", reason="needs symbolic links to the solver"
)
def test_certificate_with_space_in_paths(tmp_path):
    """The frontend certificate is produced by running JKind, and then Kind 2
    again on a file in the native input format. Besides the command lines,
    the positions in that file were not quoted: with the input file in a
    directory whose name has a space, the file could not be read back."""
    z3 = shutil.which("z3")
    jkind = shutil.which("jkind")
    if z3 is None or jkind is None:
        pytest.skip("needs z3 and jkind")
    directory = tmp_path / "my solver's tools"
    directory.mkdir()
    binary = directory / "z3"
    os.symlink(z3, binary)
    # A wrapper rather than a link, as JKind looks for its jar next to the
    # script it is started by
    wrapper = directory / "jkind"
    wrapper.write_text(f'#!/bin/sh\nexec {shlex.quote(jkind)} "$@"\n')
    wrapper.chmod(0o755)
    path = directory / "model file.luce"
    path.write_text(certificate_model)
    args = common_args | {"--timeout": "60"}
    arg_list = [arg for pair in args.items() for arg in pair]
    run = subprocess.run(
        [
            kind2_bin,
            *arg_list,
            "--smt_solver",
            "Z3",
            "--z3_bin",
            str(binary),
            "--jkind_bin",
            str(wrapper),
            "--certif",
            "true",
            str(path),
        ],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    assert run.returncode == 0, run.stdout + run.stderr
    assert "<Error>" not in run.stdout, run.stdout
    assert "JKind execution failed" not in run.stdout, run.stdout
    assert "Success generating frontend certificate" in run.stdout, run.stdout
