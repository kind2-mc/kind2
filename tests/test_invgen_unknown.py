"""The invariant generators survive a solver that answers unknown.

Z3 may do so when a model has quantifiers. The generators then stopped with an
exception. Now they give up the candidates that are false in the tentative
model of the solver, and go on with the others. If there is no such candidate,
they cannot tell whether the candidates hold in the base case, and stop with a
warning.

In the step case, they set aside the candidates the solver cannot decide, and
still prove the others.

Which queries Z3 cannot decide depends on its version, so a wrapper replaces
some of its answers with unknown.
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


def hide_answer(answer):
    """A wrapper of Z3 that replaces an answer with unknown"""
    return (
        "#!/bin/sh\n"
        f'case "$*" in *version*) exec "{z3}" "$@";; esac\n'
        f'"{z3}" "$@" | sed -u "s/^{answer}\\$/unknown/"\n'
    )


def undecided(kind, text, log):
    """A wrapper of Z3 that answers unknown, and gives no model, to the queries
    about candidates that contain the text, in the step case or in the pruning.
    It writes to the log the number of candidates of the queries: 0 or some.

    Kind 2 waits for the answer to a command before it sends the next one, so
    the wrapper can answer in place of Z3."""
    return f"""#!{sys.executable}
import os, re, subprocess, sys

if any("version" in arg for arg in sys.argv[1:]):
    os.execv({z3!r}, [{z3!r}, *sys.argv[1:]])

z3 = subprocess.Popen([{z3!r}, *sys.argv[1:]], stdin=subprocess.PIPE, text=True)

def commands():
    command, depth = "", 0
    for line in sys.stdin:
        command += line
        depth += line.count("(") - line.count(")")
        if depth == 0 and command.strip():
            yield command
            command = ""

def answer(text):
    print(text, flush=True)

asserted, kind, no_model = [], "pruning", False
for command in commands():
    words = re.findall(r"[^\\s()]+", command)
    if words[0] == "assert":
        asserted.append(command)
    elif words[0] == "push":
        kind = "initial"
    elif words[0] == "check-sat-assuming":
        # The base case also assumes the initial state. The same solver is
        # used for the step case afterwards, but not for the pruning. Nor is
        # the one that checks the properties in the initial state, which is
        # the only one that pushes.
        actlits = words[1:]
        no_model = False
        if len(actlits) > 1:
            kind = "step"
        elif kind == {kind!r}:
            about = [a for a in asserted if actlits[0] in a]
            empty = any(re.search(r"\\(not\\s+true\\s*\\)", a) for a in about)
            with open({str(log)!r}, "a") as log:
                log.write("0\\n" if empty else "some\\n")
            if any({text!r} in a for a in about):
                no_model = True
                answer("unknown")
                continue
    elif words[0] == "get-value" and no_model:
        answer('(error "there is no model")')
        continue
    z3.stdin.write(command)
    z3.stdin.flush()
z3.stdin.close()
z3.wait()
"""


def run(tmp_path, source, wrapper_source, engine, check_sat_assume):
    """The names of the valid properties and the number of warnings, once
    checked that no invariant generator failed and nothing was falsified"""
    path = tmp_path / "model.luce"
    path.write_text(source)
    wrapper = tmp_path / "z3"
    wrapper.write_text(wrapper_source)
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
    pytest.mark.parametrize("engine", ["INVGEN", "INVGENOS"]),
]


both_check_sat = pytest.mark.parametrize("check_sat_assume", ["true", "false"])


@both_check_sat
def test_tentative_model(tmp_path, engine, check_sat_assume):
    """Unknown instead of sat: the tentative models are enough to go on"""
    wrapper = hide_answer("sat")
    assert run(tmp_path, model, wrapper, engine, check_sat_assume) == (["P2"], 0)


@both_check_sat
def test_no_model(tmp_path, engine, check_sat_assume):
    """Unknown instead of unsat: nothing can be proved"""
    wrapper = hide_answer("unsat")
    assert run(tmp_path, model, wrapper, engine, check_sat_assume) == ([], 1)


def test_undecided_step(tmp_path, engine):
    """The solver cannot decide some candidates in the step case: the others
    are proved, although they are in the same query at first"""
    log = tmp_path / "log"
    source = model.replace("tel", '  check "P3" n < 41777;\ntel')
    wrapper = undecided("step", "41777", log)
    assert run(tmp_path, source, wrapper, engine, "true") == (["P2"], 0)
    assert set(log.read_text().split()) == {"some"}


def test_undecided_pruning(tmp_path, engine):
    """The solver cannot tell which invariants are trivial: none is discarded"""
    log = tmp_path / "log"
    wrapper = undecided("pruning", "", log)
    assert run(tmp_path, model, wrapper, engine, "true") == (["P2"], 0)
    assert set(log.read_text().split()) == {"some"}
