"""A refinement unrolls a recursive function before defining it.

In a compositional and modular analysis, a recursive function is abstracted
by its contract in the analyses of its callers. Once the function's own
analysis has proved its contract, the refinements of a caller unroll the
function once, then up to --rec_unrollings times, its recursive calls
abstracted by the contract, and stop there. Each refinement is an analysis
of the caller. The first analysis falsifies the
check, and the documented exit code counts every analysis, so this checks
the number of analyses of the caller and their answers. At the limit, the
counterexamples still rely on the contract of the recursive calls past the
unrollings, and they are not genuine: the check is left unknown.

The values of the calls that the check of a spurious counterexample
evaluates would otherwise prove the check in the first refinement (see
test_rec_learned_values.py): they are not learned here, with
--rec_learn_values false, so that the unrollings are what is tested.
"""

import json
import subprocess
from pathlib import Path

import pytest

from conftest import common_args, kind2_bin, run_timeout

models = (
    Path(__file__).parent / "regression" / "falsifiable" / "compositional" / "modular"
)


def answers_of_main(model, limit):
    args = common_args | {
        "--compositional": "true",
        "--modular": "true",
        "--rec_unrollings": str(limit),
        "--rec_learn_values": "false",
    }
    arg_list = [arg for pair in args.items() for arg in pair]
    run = subprocess.run(
        [kind2_bin, "-json", *arg_list, str(models / model)],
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
    return [answers["p"] if "p" in answers else list(answers.values())[0] for answers in of_main]


@pytest.mark.parametrize(
    "model, limit, expected",
    [
        # Fact(1) = 1 needs Fact(0) to be the body: two unrollings. At the
        # limit, no further refinement is tried, and the check is unknown.
        ("rec_def_contract_unrolled.luce", 1, ["falsifiable", "unknown"]),
        ("rec_def_contract_unrolled.luce", 2, ["falsifiable", "falsifiable", "valid"]),
        ("rec_def_contract_unrolled.luce", 3, ["falsifiable", "falsifiable", "valid"]),
        # Fact(3) = 6 needs Fact(0) to be the body: four unrollings
        ("rec_def_contract_refined.luce", 2, ["falsifiable"] * 2 + ["unknown"]),
        ("rec_def_contract_refined.luce", 4, ["falsifiable"] * 4 + ["valid"]),
    ],
)
def test_analyses_of_caller(model, limit, expected):
    assert answers_of_main(model, limit) == expected
