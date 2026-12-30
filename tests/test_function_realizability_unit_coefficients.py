"""A template coefficient in {-1, 0, 1} is a selection in the refutation query.

The refutation query of the function-realizability check evaluates each
template at the points of its traces, which are values of the inputs, and
these can be large. A coefficient that is an unknown was multiplied by them,
which made the solver branch on integers: its time on the same query ranged
from under a second to minutes with its random seed alone, and a Windows run
of contractck/function_max_of_three_inputs.luce went past its timeout. A
coefficient known to be -1, 0 or 1 now selects the feature, its negation or
zero instead.

Timing is no reliable check of that, so this reads the queries Kind 2 sends:
no unknown whose range is {-1, 0, 1} is multiplied, and some are selected,
so that the check is not vacuous. The model needs a comparison of its inputs
and linear leaves, and keeps its inputs large.
"""

import re
import subprocess

from conftest import common_args, kind2_bin, run_timeout

model = """
function imported D(a, b: int) returns (y: int);
(*@contract
  assume a >= 100000 and b >= 100000;
  assume true -> a >= pre a and b = pre b;
  guarantee y >= 0;
  guarantee y = a - b or y = b - a;
  guarantee true -> (pre a >= b => y >= pre y);
*)
"""

marker = "Function realizability: refutation query"

unknown = r"__C\d+"
numeral = r"(?:\d+|\(- \d+\))"


def values_of(query, c):
    """The constants [c] is compared with for equality in [query]"""
    return set(re.findall(r"\(= " + c + r" (" + numeral + r")\)", query))


def is_unit(query, c):
    """Whether the range of the unknown [c] is {-1, 0, 1}: it is equated to
    those and no other constant, and has no bounds"""
    return values_of(query, c) == {"(- 1)", "0", "1"} and not re.search(
        r"\(<= " + numeral + r" " + c + r"\)", query
    )


def test_unit_coefficients_are_selected(tmp_path):
    path = tmp_path / "unit_coefficients.luce"
    path.write_text(model)
    args = common_args | {"--enable": "CONTRACTCK"}
    arg_list = [arg for pair in args.items() for arg in pair]
    proc = subprocess.run(
        [
            kind2_bin,
            *arg_list,
            "--smt_trace",
            "true",
            "--output_dir",
            str(tmp_path / "out"),
            str(path),
        ],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    assert proc.returncode == 0, proc.stdout
    assert "The contract is realized by the function" in proc.stdout

    queries = [
        text
        for trace in (tmp_path / "out").rglob("*.smt2")
        if marker in (text := trace.read_text())
    ]
    assert queries, "no refutation query was traced"

    selected = 0
    for query in queries:
        multiplied = set(
            re.findall(r"\(\* (" + unknown + r") " + numeral + r"\)", query)
        ) | set(re.findall(r"\(\* " + numeral + r" (" + unknown + r")\)", query))
        units = {c for c in multiplied if is_unit(query, c)}
        assert not units, f"unit coefficients multiplied: {sorted(units)}"
        selected += len(
            {
                c
                for c in re.findall(r"\(ite \(= (" + unknown + r") 1\)", query)
                if is_unit(query, c)
            }
        )
    assert selected, "no unit coefficient was selected"
