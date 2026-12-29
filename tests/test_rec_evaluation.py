"""A call to a recursive function proved terminating is evaluated.

In a modular analysis, compositional or not, once the analysis of a recursive
function has proved the termination checks of its recursive calls, a call to
the function at constant arguments is evaluated while the system of the
caller is built, and its value given to the solver. In a compositional
analysis, the caller then needs no refinement to know the value of the call,
although the contract of the function, which abstracts it, does not give it;
in a non-compositional one, the value is known past the unrollings of the
function. A falsifiable run counts every analysis in its exit code, so this
checks the answers of each analysis of main.
"""

import json
import subprocess
from pathlib import Path

import pytest

from conftest import common_args, kind2_bin, run_timeout

regression = Path(__file__).parent / "regression"


COMPOSITIONAL = {"--compositional": "true", "--modular": "true"}
MODULAR = {"--modular": "true"}


def answers_of_main(model, mode=COMPOSITIONAL):
    args = common_args | mode
    arg_list = [arg for pair in args.items() for arg in pair]
    run = subprocess.run(
        [kind2_bin, "-json", *arg_list, str(regression / model)],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    of_main = []
    current = None
    for obj in json.loads(run.stdout):
        if obj.get("objectType") == "analysisStart":
            current = obj["top"]
            if current == "main":
                of_main.append({})
        elif obj.get("objectType") == "property" and current == "main":
            of_main[-1][obj["name"]] = obj["answer"]["value"]
    return of_main


def test_evaluated_calls_need_no_refinement():
    of_main = answers_of_main(
        "success/compositional/modular/rec_eval_constant_args.luce"
    )
    assert len(of_main) == 1, of_main
    assert set(of_main[0].values()) == {"valid"}, of_main[0]


def test_evaluated_value_is_the_function_value():
    of_main = answers_of_main(
        "falsifiable/compositional/modular/rec_eval_constant_args.luce"
    )
    assert of_main[0]["right"] == "valid", of_main[0]
    assert of_main[0]["wrong"] == "falsifiable", of_main[0]


def test_function_not_proved_terminating_is_not_evaluated():
    of_main = answers_of_main(
        "falsifiable/compositional/modular/rec_eval_not_terminating.luce"
    )
    assert of_main == [{"f4": "falsifiable"}], of_main


def test_evaluated_calls_in_non_compositional_analysis():
    of_main = answers_of_main(
        "success/modular/rec_eval_constant_args.luce", MODULAR
    )
    assert len(of_main) == 1, of_main
    assert set(of_main[0].values()) == {"valid"}, of_main[0]


def test_evaluated_value_in_non_compositional_analysis():
    of_main = answers_of_main(
        "falsifiable/modular/rec_eval_constant_args.luce", MODULAR
    )
    assert of_main[0]["right"] == "valid", of_main[0]
    assert of_main[0]["wrong"] == "falsifiable", of_main[0]


def test_not_terminating_not_evaluated_in_non_compositional_analysis():
    of_main = answers_of_main(
        "falsifiable/modular/rec_eval_not_terminating.luce", MODULAR
    )
    assert of_main == [{"f40": "unknown"}], of_main


def test_calls_at_outputs_of_non_recursive_functions_are_evaluated():
    for model, mode in [
        ("success/compositional/modular/rec_eval_non_rec_args.luce", COMPOSITIONAL),
        ("success/modular/rec_eval_non_rec_args.luce", MODULAR),
        (
            "success/compositional/modular/eval_non_rec_without_rec.luce",
            COMPOSITIONAL,
        ),
    ]:
        of_main = answers_of_main(model, mode)
        assert len(of_main) == 1, (model, of_main)
        assert set(of_main[0].values()) == {"valid"}, (model, of_main[0])


def test_non_recursive_value_is_the_function_value():
    of_main = answers_of_main(
        "falsifiable/compositional/modular/rec_eval_non_rec_args.luce"
    )
    assert of_main[0]["right"] == "valid", of_main[0]
    assert of_main[0]["wrong"] == "falsifiable", of_main[0]


@pytest.mark.parametrize("arrays", [{}, {"--smt_arrays": "true"}])
def test_calls_reading_free_global_constants_are_evaluated(arrays):
    # The evaluator declares the free global constants the definitions read,
    # with the constraints on them,
    # and, without the theory of arrays, the sort of an array constant
    of_main = answers_of_main(
        "success/modular/rec_eval_free_global_constants.luce", MODULAR | arrays
    )
    assert of_main == [{"f": "valid", "h": "valid", "c": "valid"}], of_main
