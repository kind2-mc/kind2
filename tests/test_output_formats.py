"""The machine-readable output formats have to stay machine-readable.

The rest of the suite reads exit codes alone, so nothing in it notices
`--json` or `--xml` output that no consumer can parse. These cases pin down
the shapes that have broken it: a name or an expression holding a character
the format gives a meaning to, a value with no literal of its own, and a
list whose separators have to look past the entries that print nothing.
"""

import json
import shutil
import subprocess
import xml.etree.ElementTree as ET
from pathlib import Path

import pytest

from conftest import common_args, kind2_bin, run_timeout

models_dir = Path(__file__).parent / "regression"

# Models whose output has, at one time or another, not been parseable
models = [
    # A property expression that pretty-prints over more than one line
    "success/output_multiline_expr.luce",
    # Property names holding quotes, backslashes and angle brackets
    "success/output_escaped_names.luce",
    # An uninterpreted sort: neither its name nor its values are JSON literals
    "falsifiable/abstract_type.luce",
    # A constructor taking no fields, which is a constant, not an application
    "falsifiable/adt_selector_nested.luce",
    # An empty set, and a subnode printing nothing after one that printed
    "falsifiable/gen_call_in_type_decl.luce",
    # Monomorphized node names, which carry their type arguments in <>
    "success/poly_bug2.luce",
    # Calls in subnodes whose argument is exactly a free global constant
    "falsifiable/output_input_bound_to_constant.luce",
]

# The names `output_escaped_names.luce` gives its properties. Escaping has to
# carry them out and back unchanged, rather than rewrite them.
escaped_names = {
    'a "quoted" name',
    "a back\\slash name",
    "angle <brackets> & amp",
}


def output_of(model, log_format, *extra_args):
    arg_list = [arg for pair in common_args.items() for arg in pair]
    run = subprocess.run(
        [kind2_bin, log_format, *arg_list, *extra_args, str(models_dir / model)],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    return run.stdout


@pytest.mark.parametrize("model", models)
def test_json_output_parses(model):
    json.loads(output_of(model, "-json"))


@pytest.mark.parametrize("model", models)
def test_xml_output_parses(model):
    ET.fromstring(output_of(model, "-xml"))


def test_property_names_survive_json():
    names = {
        obj["name"]
        for obj in json.loads(output_of("success/output_escaped_names.luce", "-json"))
        if obj.get("objectType") == "property"
    }
    assert escaped_names <= names


def test_property_names_survive_xml():
    results = ET.fromstring(output_of("success/output_escaped_names.luce", "-xml"))
    names = {prop.get("name") for prop in results.iter("Property")}
    assert escaped_names <= names


def subnodes_named(node, name):
    if node["name"] == name:
        yield node
    for sub in node.get("subnodes", []):
        yield from subnodes_named(sub, name)


def test_input_bound_to_constant_printed():
    # The input of a call whose argument is a free global constant takes the
    # value of the constant, rather than being missing from the counterexample
    for obj in json.loads(
        output_of("falsifiable/output_input_bound_to_constant.luce", "-json")
    ):
        if obj.get("objectType") != "property" or "counterExample" not in obj:
            continue
        top = obj["counterExample"][0]
        constant = next(s for s in top["streams"] if s["name"] == "N")
        callees = [
            node
            for name in ("S", "R")
            for node in subnodes_named(top, name)
        ]
        assert callees, obj["name"]
        for callee in callees:
            inputs = [s for s in callee["streams"] if s["class"] == "input"]
            assert [s["name"] for s in inputs] == ["x"], obj["name"]
            # The outermost call of R is the one applied to the constant
            if callee is callees[0]:
                assert inputs[0]["instantValues"] == constant["instantValues"]


# The certification post-analyses: they report their progress, and run Kind 2
# a second time on the observer of the front end when jKind is available.
# Neither the progress messages nor the document of the second run may land
# in the output as is: they used to, in the middle of the document (#1910).
certification_modes = [
    pytest.param(["--certif", "true"], id="certif"),
    pytest.param(
        ["--proof", "true"],
        id="proof",
        marks=pytest.mark.skipif(
            shutil.which("cvc5") is None, reason="proofs require cvc5"
        ),
    ),
]


@pytest.mark.parametrize("mode", certification_modes)
def test_json_output_parses_with_certification(mode, tmp_path):
    json.loads(
        output_of(
            "success/output_certification.luce", "-json", *mode, "--output_dir", str(tmp_path)
        )
    )


@pytest.mark.parametrize("mode", certification_modes)
def test_xml_output_parses_with_certification(mode, tmp_path):
    ET.fromstring(
        output_of(
            "success/output_certification.luce", "-xml", *mode, "--output_dir", str(tmp_path)
        )
    )
