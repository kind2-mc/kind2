"""The invariant generators survive a model that gives a quantified formula as
the value of a variable.

A property is defined by a state variable, `(= p (forall ...))`, which the
Boolean invariant generators take as a candidate. When cvc5 satisfies a query
without deciding the quantified formula, get-value may return the formula
itself rather than a value. The generators then could not evaluate the
candidate and stopped with an exception. They now drop it and go on with the
others.

cvc5 computes most of these values with a subsolver. A wrapper turns it off,
so that the formula is returned for a simple model.
"""

import json
import shutil
import subprocess
import sys

import pytest

from conftest import common_args, kind2_bin, run_timeout

# P4 is proved by the invariant generators only: BMC proves nothing
model = """
node main(c: bool; x: int) returns (n: int);
let
  n = 0 -> if c then pre n + 1 else pre n;
  check "P1" n < 5;
  check "P2" forall (y: int) (y > 2 and y < 4) ==> y = 3;
  check "P3" forall (y: int) (y > x) ==> y > n;
  check "P4" n >= 0;
tel
"""

cvc5 = shutil.which("cvc5")
option = "--no-check-model-subsolver"


def has_option():
    probe = subprocess.run(
        [cvc5, option, "--version"], capture_output=True, timeout=30
    )
    return probe.returncode == 0


@pytest.mark.skipif(cvc5 is None, reason="needs cvc5")
@pytest.mark.skipif(
    sys.platform == "win32",
    reason="needs a POSIX shell to pass cvc5 an extra option",
)
@pytest.mark.parametrize("engine", ["INVGEN", "INVGENOS"])
def test_invgen_quantified_value(tmp_path, engine):
    if not has_option():
        pytest.skip(f"needs a cvc5 with {option}")
    path = tmp_path / "model.luce"
    path.write_text(model)
    wrapper = tmp_path / "cvc5"
    wrapper.write_text(
        "#!/bin/sh\n"
        f'if [ "$1" = --version ]; then exec "{cvc5}" --version; fi\n'
        f'exec "{cvc5}" {option} "$@"\n'
    )
    wrapper.chmod(0o755)

    # P2 is never proved, and Kind 2 stops at the timeout
    args = common_args | {"--timeout": "5"}
    proc = subprocess.run(
        [
            kind2_bin, "-json", *[a for pair in args.items() for a in pair],
            "--smt_solver", "cvc5", "--cvc5_bin", str(wrapper),
            "--enable", "BMC", "--enable", engine, str(path),
        ],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    output = json.loads(proc.stdout)
    assert not any(
        "invariant generator" in str(obj.get("value"))
        for obj in output
        if obj.get("objectType") == "log"
        and obj.get("level") in ("error", "fatal")
    ), proc.stdout
    answers = {
        obj["name"]: obj["answer"]["value"]
        for obj in output
        if obj.get("objectType") == "property"
    }
    assert answers.get("P1") == "falsifiable", proc.stdout
    assert answers.get("P2") != "falsifiable", proc.stdout
    assert answers.get("P3") == "falsifiable", proc.stdout
    assert answers.get("P4") == "valid", proc.stdout
