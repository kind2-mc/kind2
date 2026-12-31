"""The invariant generators survive a model that gives a quantified formula as
the value of a variable.

A property is defined by a state variable, `(= p (forall ...))`, which the
Boolean invariant generators take as a candidate. When cvc5 satisfies a query
without deciding the quantified formula, get-value may return the formula
itself rather than a value. The generators then could not evaluate the
candidate and stopped with an exception. They now drop it and go on with the
others, and Kind 2 warns that the solver did not compute the value.

cvc5 computes most of these values with a subsolver, but not if the formula
has a value of an uninterpreted sort, as in the model with an abstract type. In
the other one, a wrapper turns the subsolver off, so that the formula is
returned.

The test with the abstract type fails for want of the warning once cvc5
computes the value (https://github.com/cvc5/cvc5/issues/13508). It has no
purpose from then on, and can be removed.
"""

import json
import shutil
import subprocess
import sys

import pytest

from conftest import (
    common_args,
    kind2_bin,
    quantified_value_warning,
    run_timeout,
)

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

# P3 is proved by the invariant generators only
model_abstract_type = """
type T;
node main(a: T; c: bool) returns (n: int);
let
  n = 0 -> if c then pre n + 1 else pre n;
  check "P1" n < 5;
  check "P2" forall (x: T) x = a;
  check "P3" n >= 0;
tel
"""

cvc5 = shutil.which("cvc5")
option = "--no-check-model-subsolver"


def has_option():
    probe = subprocess.run(
        [cvc5, option, "--version"], capture_output=True, timeout=30
    )
    return probe.returncode == 0


def run(path, engine, *solver_args):
    """The answers for the properties, once checked that the solver gave a
    quantified formula, that Kind 2 warned about it once, and that no
    invariant generator failed"""
    # Kind 2 stops at the timeout if a property is left undecided
    args = common_args | {"--timeout": "5"}
    proc = subprocess.run(
        [
            kind2_bin, "-json", *[a for pair in args.items() for a in pair],
            "--smt_solver", "cvc5", *solver_args,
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
    warnings = [
        obj
        for obj in output
        if obj.get("objectType") == "log"
        and quantified_value_warning in str(obj.get("value"))
    ]
    assert len(warnings) == 1, proc.stdout
    assert warnings[0]["level"] == "warn", proc.stdout
    return {
        obj["name"]: obj["answer"]["value"]
        for obj in output
        if obj.get("objectType") == "property"
    }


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

    answers = run(path, engine, "--cvc5_bin", str(wrapper))
    assert answers.get("P1") == "falsifiable", answers
    # P2 is valid, but none of the engines proves it
    assert answers.get("P2") != "falsifiable", answers
    assert answers.get("P3") == "falsifiable", answers
    assert answers.get("P4") == "valid", answers


@pytest.mark.skipif(cvc5 is None, reason="needs cvc5")
@pytest.mark.parametrize("engine", ["INVGEN", "INVGENOS"])
def test_invgen_quantified_value_abstract_type(tmp_path, engine):
    path = tmp_path / "model.luce"
    path.write_text(model_abstract_type)
    answers = run(path, engine)
    assert answers == {
        "P1": "falsifiable",
        "P2": "falsifiable",
        "P3": "valid",
    }
