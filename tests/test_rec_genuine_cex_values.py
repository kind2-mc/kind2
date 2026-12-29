"""A counterexample that reaches a call of a recursive function past its
unrollings, and that is shown genuine, is reported with the values the
function has for that call.

The engines give such a call any value that falsifies the property. The check
that the counterexample is genuine only keeps its inputs, and finds an execution
where the call has the value of the function: that execution is the one
reported. Here `max(22, [2, 2, 3])` is 22, which falsifies `m = 3`, while the
engines' counterexample may have `m = 2` through a value of 2 for the call past
the unrollings.
"""

import json
import subprocess
from pathlib import Path

import pytest

from conftest import common_args, kind2_bin, run_timeout

model = (
    Path(__file__).parent
    / "regression"
    / "falsifiable"
    / "rec_genuine_cex_cutoff_values.luce"
)


@pytest.mark.parametrize(
    "mode",
    [
        [],
        ["--modular", "true"],
        ["--compositional", "true"],
        ["--modular", "true", "--compositional", "true"],
    ],
    ids=["default", "modular", "compositional", "modular-compositional"],
)
def test_cex_has_values_of_function(mode):
    arg_list = [arg for pair in common_args.items() for arg in pair]
    run = subprocess.run(
        [kind2_bin, "-json", *arg_list, *mode, str(model)],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    found = [
        obj
        for obj in json.loads(run.stdout)
        if obj.get("objectType") == "property"
        and obj["name"] == "C4"
        and obj["answer"]["value"] == "falsifiable"
    ]
    assert len(found) == 1, run.stdout
    streams = {
        stream["name"]: stream["instantValues"][0][1]
        for stream in found[0]["counterExample"][0]["streams"]
    }
    assert streams["n"] == 22, streams
    assert streams["m"] == 22, streams
