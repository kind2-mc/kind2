"""Set operations are compiled to array terms, not to helper variables.

An empty set, a set insertion, and a set union, intersection or difference
were each abstracted into a fresh local variable of a set type, defined
pointwise by a quantified equation that the solver had to instantiate. They
are now compiled to terms that are rewritten away where a membership test
reads them: the membership test of a union is a disjunction of membership
tests, and so on. The only set-typed variable the solver sees below is the
output S, whose definition is the only quantified equation for a set.
"""

import json
import re
import subprocess

import pytest

from conftest import common_args, kind2_bin, run_timeout

model = """
node N(x, y: int) returns (S: set<int>);
let
  S = {x} -> pre S + {y} - ({x} * {y});
  check "valid" y in ({}@<int> + {y}) * (S + {y});
  check "falsifiable" x in S;
tel
"""


@pytest.mark.parametrize("arrays", ["false", "true"])
def test_no_set_helper_variables(tmp_path, arrays):
    path = tmp_path / "set_terms.lus"
    path.write_text(model)
    args = common_args | {"--timeout": "30", "--smt_arrays": arrays}
    arg_list = [arg for pair in args.items() for arg in pair]
    proc = subprocess.run(
        [
            kind2_bin,
            "-json",
            *arg_list,
            "--smt_trace",
            "--output_dir",
            str(tmp_path / "out"),
            str(path),
        ],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    objs = json.loads(proc.stdout)
    errors = [
        obj["value"]
        for obj in objs
        if obj.get("objectType") == "log"
        and obj.get("level") in ("error", "fatal")
    ]
    assert errors == [], errors
    answers = {
        obj["name"]: obj["answer"]["value"]
        for obj in objs
        if obj.get("objectType") == "property"
    }
    assert answers == {"valid": "valid", "falsifiable": "falsifiable"}, answers
    traces = " ".join(
        trace.read_text() for trace in (tmp_path / "out").rglob("*.smt2")
    )
    traces = " ".join(traces.split())
    set_vars = set(
        re.findall(r"\(declare-fun (\S+?)@\d+ \(\) \(F?Array Int Bool\)\)", traces)
    )
    assert len(set_vars) == 1, set_vars
