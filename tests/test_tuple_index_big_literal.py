"""A tuple index above 2^62 - 1 is reported as out of bounds (issue #1907).

The type checker read a tuple index with OCaml's native integers. A
projection 't[4611686018427387904]' made it fail with 'Failure("int_of_string")'
(reported as an error opening the input file), and an update
't[4611686018427387904 := 0]' was rejected as not being an integer literal.
The regression tree only reads exit codes, which do not tell the update's
misleading error from the right one; this test checks the message.
"""

import pytest

from conftest import common_args, kind2_bin, run_kind2

model = """
node top(t: [int, int]) returns (y: {});
let
  y = {};
tel
"""


@pytest.mark.parametrize(
    "ty, expr",
    [
        ("int", "t[4611686018427387904]"),
        ("[int, int]", "t[4611686018427387904 := 0]"),
    ],
)
def test_tuple_index_big_literal(tmp_path, ty, expr):
    lus = tmp_path / "tuple.luce"
    lus.write_text(model.format(ty, expr))
    arg_list = [arg for pair in common_args.items() for arg in pair]
    proc = run_kind2([kind2_bin, *arg_list, "--only_parse", "true", str(lus)])
    output = proc.stdout.decode(errors="replace")
    expected = "Index 4611686018427387904 is out of bounds for tuple type [int, int]"
    assert expected in output, output
    assert proc.returncode == 3, output
