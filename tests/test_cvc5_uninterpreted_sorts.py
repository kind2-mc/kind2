"""cvc5 accepts the uninterpreted sorts Kind 2 declares (#1935).

Kind 2 declares every uninterpreted sort still in its table of types,
including the type parameter of a polymorphic function that no term uses any
more once the function is instantiated, and the logic it inferred did not
count a sort as uninterpreted. cvc5 refused the declaration under a logic
without UF ("Free sort symbols not allowed in LIA"), and every engine failed.
"""

import json
import shutil
import subprocess

import pytest

from conftest import common_args, kind2_bin, run_timeout

models = {
    # The type parameter is no longer used once F is instantiated at int
    "unused_type_parameter": """
transparent function F<T>(x: T) returns (y: T)
let
  y = x;
tel

node Main(a: int) returns ()
let
  check forall (i: int) F@<int>(a) = a;
tel
""",
    # A term of an uninterpreted sort, in a system that is otherwise
    # quantifier-free linear integer arithmetic
    "used_abstract_type": """
type T;

node Main(a: int; t1, t2: T) returns ()
let
  check a + 1 > a;
  check t1 = t1;
  check (if a > 0 then t1 else t2) = (if a > 0 then t1 else t2);
tel
""",
}


@pytest.mark.skipif(shutil.which("cvc5") is None, reason="needs cvc5")
@pytest.mark.parametrize("name", list(models))
def test_cvc5_uninterpreted_sorts(tmp_path, name):
    path = tmp_path / "model.lus"
    path.write_text(models[name])
    arg_list = [arg for pair in common_args.items() for arg in pair]
    proc = subprocess.run(
        [kind2_bin, "-json", *arg_list, "--smt_solver", "cvc5", str(path)],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    output = json.loads(proc.stdout)
    assert not any(
        obj.get("objectType") == "log" and obj.get("level") == "error"
        for obj in output
    ), proc.stdout
    answers = [
        obj["answer"]["value"]
        for obj in output
        if obj.get("objectType") == "property"
    ]
    assert answers and all(a == "valid" for a in answers), proc.stdout
