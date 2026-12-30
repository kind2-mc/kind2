"""JSON stream output flags constant inputs with `"constant": true`.

ADT streams are rebuilt from their hidden fields and printed by a printer of
their own, so a flag added for scalar inputs alone would not reach them. This
reads the counterexample back and checks the flag on constant and
non-constant inputs of both kinds.
"""

import json
import subprocess
from pathlib import Path

from conftest import common_args, kind2_bin, run_timeout

falsifiable = Path(__file__).parent / "regression" / "falsifiable"


def cex_streams(model):
    """The streams of the counterexample of the falsified property, by name."""
    arg_list = [arg for pair in common_args.items() for arg in pair]
    run = subprocess.run(
        [kind2_bin, "-json", *arg_list, str(falsifiable / model)],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    found = [
        obj
        for obj in json.loads(run.stdout)
        if obj.get("objectType") == "property"
        and obj["answer"]["value"] == "falsifiable"
        and "counterExample" in obj
    ]
    assert len(found) == 1, run.stdout
    return {
        stream["name"]: stream
        for stream in found[0]["counterExample"][0]["streams"]
    }


def test_constant_inputs_are_flagged():
    streams = cex_streams("const_input_flag.luce")
    for name, typ in [("c", "adt"), ("k", "int")]:
        assert streams[name]["type"] == typ, streams[name]
        assert streams[name]["class"] == "input", streams[name]
        assert streams[name].get("constant") is True, streams[name]


def test_other_inputs_are_not_flagged():
    streams = cex_streams("const_input_flag.luce")
    for name, typ in [("d", "adt"), ("i", "int")]:
        assert streams[name]["type"] == typ, streams[name]
        assert streams[name]["class"] == "input", streams[name]
        assert "constant" not in streams[name], streams[name]
