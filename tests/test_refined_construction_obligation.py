"""One subtype obligation per record or constructor expression.

A record or constructor expression whose field types carry a refinement is
checked where a constant expression is expected by declaring a constant of
its type: the declared type of that constant yields the obligation. Two
situations used to report the same obligation twice. A construction that is
the whole definition of a constant already declared at its type needs no
constant of its own, since the user's declaration yields the same obligation.
And a construction in the type of an input is met twice, once for the node's
signature and once more while its body re-desugars that type. A construction in
a global constant read by another one is met once, since the obligations are
collected before the definitions are inlined into their uses.
"""

import json
import subprocess

import pytest

from conftest import code_to_expected, common_args, kind2_bin, run_timeout

# The construction is the whole definition of a constant of exactly its type
declared_type = """
type R = struct { f: subtype { w: int | w >= 0 } };

node N(x: int) returns (y: int);
const K: R = R { f = 0 };
let
  y = x + K.f;
tel
"""

# The construction is in the type of an input, and the body is desugared too
signature_and_body = """
type R = struct { f: subtype { w: int | w >= 1 } };

node N(r: bool; x: subtype { v: int | v >= (R { f = 2 }).f }) returns (y: int);
let
  restart
    y = 0 -> pre y + x;
  every r end
  check "p" y >= 0;
tel
"""

# The constructions are nested in the value of a constant whose declared type
# yields obligations over the whole value
nested_in_declared_type = """
type Nat = subtype { n: int | n >= 0 };
type Inner = struct { a: Nat };
type Outer = struct { i: Inner; ar: Inner^2 };

const c: Outer = Outer {
  i = Inner { a = 1 };
  ar = [Inner { a = 2 }, Inner { a = 3 }]
};

node N(x: int) returns (y: int);
let
  y = x + c.i.a;
tel
"""

# The construction is the whole argument for a constant parameter declared at
# its type, whose own obligation is the same one
argument_for_constant_parameter = """
type Nat = subtype { n: int | n >= 0 };
type R = struct { a: Nat };

node M(const r: R; x: int) returns (y: int);
let
  y = r.a + x;
tel

node N(x: int) returns (y: int);
let
  y = M(R { a = 1 }, x);
tel
"""

# The components of a collection that an update leaves in place are covered by
# the declared type, the one it replaces is not
updated_collection = """
type Nat = subtype { n: int | n >= 0 };
type R = struct { f: Nat };

const a: R^2 = [R { f = 1 }, R { f = 2 }][0 := R { f = 3 }];

node N(x: int) returns (y: int);
let
  y = x + a[0].f;
tel
"""

# Each update of the chain writes a key of its own, so every value in it is
# part of the map the declaration covers
update_chain = """
type Nat = subtype { n: int | n >= 0 };
type R = struct { f: Nat };

const m: map<int, R> = map[]@<int, R>[0 := R { f = 1 }][1 := R { f = 2 }];

node N(x: int) returns (y: int);
let
  y = x + m[1].f;
tel
"""

# A label update replaces one field of the record literal it extends: the other
# field is covered by the declared type, the replaced one is not, and neither is
# the literal itself
updated_record = """
type Nat = subtype { n: int | n >= 0 };
type Inner = struct { a: Nat };
type R = struct { i: Inner; j: Inner };

const r: R = (R { i = Inner { a = 1 }; j = Inner { a = 2 } })[i := Inner { a = 3 }];

node N(x: int) returns (y: int);
let
  y = x + r.i.a;
tel
"""

# The parameter of a polymorphic node is declared at its own type variable, so
# the obligation of the argument is the same one once the type arguments of the
# call are put in
argument_for_polymorphic_parameter = """
type Nat = subtype { n: int | n >= 0 };
type Box<T> = struct { v: T; g: Nat };

node M<T>(const b: Box<T>; x: int) returns (y: int);
let
  y = b.g + x;
tel

node N(x: int) returns (y: int);
let
  y = M@<int>(Box@<int> { v = 1; g = 2 }, x);
tel
"""

# The construction is in a global constant that another one reads
read_by_another_constant = """
type R = struct { f: subtype { w: int | w >= 0 } };

const A: int = (R { f = 0 }).f;
const B: int = A + 1;

node N(x: int) returns (y: int);
let
  y = x + B;
tel
"""

# The obligations each model is expected to have: the one of the user's own
# declaration, the one of the construction together with the one of the input's
# refinement at the call, the ones of the declared type over the whole value,
# the one of the parameter at the call, and the one of the construction
cases = [
    (declared_type, ["SubType[L5C1]"]),
    (signature_and_body, ["SubType[L4C45]", "SubType[L6C3]"]),
    (nested_in_declared_type, ["SubType[L6C1]_1", "SubType[L6C1]_2"]),
    (argument_for_constant_parameter, ["M[L12C7].SubType[L5C8]"]),
    (updated_collection, ["SubType[L5C1]", "SubType[L5C17]"]),
    (update_chain, ["SubType[L5C1]"]),
    (
        updated_record,
        [
            "SubType[L6C1]_1",
            "SubType[L6C1]_2",
            "SubType[L6C15]_1",
            "SubType[L6C15]_2",
            "SubType[L6C23]",
        ],
    ),
    (argument_for_polymorphic_parameter, ["M<int>[L12C7].SubType[L5C11]"]),
    (read_by_another_constant, ["SubType[L4C17]"]),
]
case_ids = [
    "declared_type",
    "signature_and_body",
    "nested_in_declared_type",
    "argument_for_constant_parameter",
    "updated_collection",
    "update_chain",
    "updated_record",
    "argument_for_polymorphic_parameter",
    "read_by_another_constant",
]


@pytest.mark.parametrize("model,expected", cases, ids=case_ids)
def test_one_obligation_per_construction(tmp_path, model, expected):
    path = tmp_path / "refined_construction.luce"
    path.write_text(model)
    args = common_args | {"--timeout": "60"}
    arg_list = [arg for pair in args.items() for arg in pair]
    proc = subprocess.run(
        [kind2_bin, "-json", *arg_list, str(path)],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    assert code_to_expected.get(proc.returncode) == "success", (
        proc.returncode,
        proc.stdout,
        proc.stderr,
    )
    objs = json.loads(proc.stdout)
    subtypes = sorted(
        {
            obj["name"]
            for obj in objs
            if obj.get("objectType") == "property"
            and "SubType" in obj["name"]
        }
    )
    assert subtypes == sorted(expected), subtypes
