"""Kind 2 reads all of what cvc5 writes when generating a proof, and
reports a cvc5 run that fails as such (#1915).

Kind 2 used to start cvc5 for a proof, read its standard output and leave
it there: its standard error was never read and its exit status never
checked. A cvc5 writing more to its standard error than a pipe holds then
blocked on the write, and Kind 2 waited on its standard output forever; a
cvc5 exiting with an error, or answering something else than `unsat`, was
only reported as a proof not starting with `unsat`, without the status or
what cvc5 said.

The cvc5 below is a wrapper around the installed one that misbehaves when
asked for a proof only.
"""

import shutil
import sys

import pytest

from conftest import LustreTimeout, kind2_bin, run_kind2

model = """
node main(x: int) returns (y: int);
let
  y = 0 -> pre y + 1;
  check y >= 0;
tel
"""

cvc5 = shutil.which("cvc5")

# What the wrapper does before or instead of running cvc5 on a proof query
misbehaviours = {
    # Far more than a pipe holds (64 KiB on Linux) on standard error, then
    # the proof
    "noisy": "head -c 1000000 /dev/zero | tr '\\0' x >&2\n",
    # An error and no proof
    "failing": (
        'echo \'(error "the wrapper failed")\'\n'
        "echo 'wrapper: something broke' >&2\n"
        "exit 3\n"
    ),
    # Another answer than unsat, and a successful exit
    "unknown": (
        "echo unknown\n"
        "echo 'wrapper: gave up' >&2\n"
        "exit 0\n"
    ),
}


def run_with_wrapper(tmp_path, misbehaviour):
    path = tmp_path / "model.luce"
    path.write_text(model)
    wrapper = tmp_path / "cvc5"
    wrapper.write_text(
        "#!/bin/sh\n"
        'case " $* " in *" --dump-proofs "*)\n'
        f"{misbehaviours[misbehaviour]}"
        ";; esac\n"
        f'exec "{cvc5}" "$@"\n'
    )
    wrapper.chmod(0o755)
    try:
        res = run_kind2(
            [kind2_bin, "--color", "false", "--timeout", "60",
             "--proof", "true", "--cvc5_bin", str(wrapper), str(path)],
            timeout=120,
        )
    except LustreTimeout as e:
        pytest.fail(
            "Kind 2 did not finish generating the proof:\n"
            + e.output.decode("utf-8", errors="replace")
        )
    return path, res.stdout.decode("utf-8", errors="replace")


pytestmark = [
    pytest.mark.skipif(cvc5 is None, reason="needs cvc5"),
    pytest.mark.skipif(
        sys.platform == "win32", reason="the cvc5 wrapper is a shell script"
    ),
]


def test_noisy_stderr(tmp_path):
    path, output = run_with_wrapper(tmp_path, "noisy")
    assert "<Error>" not in output, output
    proofs = tmp_path / f"{path.name}.out" / "proofs.1"
    assert (proofs / "kind_2_proof.cpc").stat().st_size > 0, output


def test_failing_run_reported(tmp_path):
    _, output = run_with_wrapper(tmp_path, "failing")
    assert "cvc5 exited with status 3" in output, output
    assert '(error "the wrapper failed")' in output, output
    assert "wrapper: something broke" in output, output
    assert "Expected 'unsat'" not in output, output


def test_other_answer_reported(tmp_path):
    _, output = run_with_wrapper(tmp_path, "unknown")
    assert "cvc5 did not answer 'unsat'" in output, output
    assert "unknown" in output, output
    assert "wrapper: gave up" in output, output
