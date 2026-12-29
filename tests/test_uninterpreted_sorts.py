"""The SMT solvers accept the uninterpreted sorts Kind 2 declares (#1935).

Kind 2 declares every uninterpreted sort still in its table of types,
including the type parameter of a polymorphic function that no term uses any
more once the function is instantiated, and the logic it infers does not
count a sort as uninterpreted. cvc5 refused the declaration under a logic
without UF ("Free sort symbols not allowed in LIA"), and every engine failed.

cvc5 now gets UF in its logic when there is a sort to declare. The other
solvers take the declaration without UF and get the logic as before: OpenSMT
in particular refuses UF together with arithmetic. With UF, cvc5 does not get
--bitblast=eager either, which does not support model generation with
uninterpreted functions, and a bit-vector system then failed in every engine
that asks for a model.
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
    # A bit-vector system with an uninterpreted sort, the type parameter of F
    "bit_vectors": """
transparent function F<T>(x: T) returns (y: T)
let
  y = x;
tel

node Main(a: uint8) returns ()
let
  check F@<uint8>(a) = a;
tel
""",
}

# OpenSMT does not support quantifiers
cases = [
    ("cvc5", "cvc5", "unused_type_parameter"),
    ("cvc5", "cvc5", "used_abstract_type"),
    ("cvc5", "cvc5", "bit_vectors"),
    ("OpenSMT", "opensmt", "used_abstract_type"),
]


@pytest.mark.parametrize(
    "solver, solver_exe, name",
    [
        pytest.param(
            *case,
            id=f"{case[0]}-{case[2]}",
            marks=pytest.mark.skipif(
                shutil.which(case[1]) is None, reason=f"needs {case[1]}"
            ),
        )
        for case in cases
    ],
)
def test_uninterpreted_sorts(tmp_path, solver, solver_exe, name):
    path = tmp_path / "model.luce"
    path.write_text(models[name])
    arg_list = [arg for pair in common_args.items() for arg in pair]
    proc = subprocess.run(
        [kind2_bin, "-json", *arg_list, "--smt_solver", solver, str(path)],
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

