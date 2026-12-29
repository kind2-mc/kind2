"""A constructor value whose type came from a type parameter reads back the
same as one written at the type directly.

ADT desugaring fills the payload fields of the constructors not selected with
the default value of their type. Inside a polymorphic declaration that type is
a type parameter, so the default is left as a placeholder and resolved once the
declaration is instantiated. The expression a property is reported under is
recorded from the source, which the placeholder reaches: a property over
`None@<T>` in a node instantiated at `int` printed the placeholder where the
same property written `None@<int>` prints `0`, and the record still carried the
type parameter in its name.

The rest of the suite reads exit codes alone, so nothing else notices what a
property prints. These cases pair a polymorphic model with the model that
writes the same type out by hand, and require the two to read back
identically. What the default actually is stays the concrete model's business;
only the agreement is asserted.

The name of the instance a type argument gives rise to is a separate matter and
is not asserted here: a record type argument names its instance by its structure
("Option<Rec { f: int }>") when the argument was inferred, and by its declared
name ("Option<Rec>") when it was written out. That holds with no type parameter
and no constructor value anywhere, so the record case below pairs with no
concrete control and only requires that no placeholder is reported.
"""

import json
import subprocess

import pytest

from conftest import common_args, kind2_bin, run_timeout

# A refinement on an output, the payload a scalar
scalar_poly = """
datatype Option<T> = None | Some(value: T);

node G<T>(x: T) returns (y: subtype { o: Option<T> | o <> None@<T> });
let
  y = Some(x);
tel

node main(x: int) returns (ok: bool);
let
  ok = Some?(G(x));
  check ok;
tel
"""

scalar_concrete = """
datatype Option<T> = None | Some(value: T);

node G(x: int) returns (y: subtype { o: Option<int> | o <> None@<int> });
let
  y = Some(x);
tel

node main(x: int) returns (ok: bool);
let
  ok = Some?(G(x));
  check ok;
tel
"""

# A guarantee, the payload an array
array_poly = """
datatype Option<T> = None | Some(value: T);

node G<T>(x: T) returns (y: Option<T>);
(*@contract guarantee y <> None@<T>; *)
let
  y = Some(x);
tel

node main(x: int^2) returns (ok: bool);
let
  ok = Some?(G(x));
  check ok;
tel
"""

array_concrete = """
datatype Option<T> = None | Some(value: T);

node G(x: int^2) returns (y: Option<int^2>);
(*@contract guarantee y <> None@<int^2>; *)
let
  y = Some(x);
tel

node main(x: int^2) returns (ok: bool);
let
  ok = Some?(G(x));
  check ok;
tel
"""

# A nested datatype payload, whose own default is a constructor value
nested_poly = """
datatype Option<T> = None | Some(value: T);

node G<T>(x: Option<T>) returns (y: subtype { o: Option<Option<T>> | o <> None@<Option<T>> });
let
  y = Some(x);
tel

node main(x: int) returns (ok: bool);
var o: Option<int>;
let
  o = Some(x);
  ok = Some?(G(o));
  check ok;
tel
"""

nested_concrete = """
datatype Option<T> = None | Some(value: T);

node G(x: Option<int>) returns (y: subtype { o: Option<Option<int>> | o <> None@<Option<int>> });
let
  y = Some(x);
tel

node main(x: int) returns (ok: bool);
var o: Option<int>;
let
  o = Some(x);
  ok = Some?(G(o));
  check ok;
tel
"""

# A record payload, whose default is a record value rather than a constant
record_poly = """
datatype Option<T> = None | Some(value: T);
type Rec = struct { f: int };

node G<T>(x: T) returns (y: subtype { o: Option<T> | o <> None@<T> });
let
  y = Some(x);
tel

node main(x: Rec) returns (ok: bool);
let
  ok = Some?(G(x));
  check ok;
tel
"""


def generated_exprs(tmp_path, name, model):
    """The source expressions of the properties Kind 2 generated for `model`,
    that is, every property but the one the model checks itself."""
    path = tmp_path / name
    path.write_text(model)
    arg_list = [arg for pair in common_args.items() for arg in pair]
    run = subprocess.run(
        [kind2_bin, "-json", *arg_list, str(path)],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    objs = json.loads(run.stdout)
    errors = [
        obj["value"]
        for obj in objs
        if obj.get("objectType") == "log" and obj.get("level") in ("error", "fatal")
    ]
    assert errors == [], errors
    # "PropAnnot" is a check the model writes itself; every other source is a
    # property Kind 2 generated, which is what carries a constructor value
    return [
        obj["expr"]
        for obj in objs
        if obj.get("objectType") == "property" and obj.get("source") != "PropAnnot"
    ]


@pytest.mark.parametrize(
    "case,poly,concrete",
    [
        ("scalar", scalar_poly, scalar_concrete),
        ("array", array_poly, array_concrete),
        ("nested", nested_poly, nested_concrete),
    ],
)
def test_default_reads_back_as_written_at_the_type(tmp_path, case, poly, concrete):
    poly_exprs = generated_exprs(tmp_path, f"{case}_poly.luce", poly)
    concrete_exprs = generated_exprs(tmp_path, f"{case}_concrete.luce", concrete)
    assert poly_exprs, "the model generated no property to read back"
    # Properties are reported in the order the engines settle them
    assert sorted(poly_exprs) == sorted(concrete_exprs)


@pytest.mark.parametrize(
    "case,model",
    [
        ("scalar", scalar_poly),
        ("array", array_poly),
        ("nested", nested_poly),
        ("record", record_poly),
    ],
)
def test_no_placeholder_is_reported(tmp_path, case, model):
    for expr in generated_exprs(tmp_path, f"{case}_poly.luce", model):
        assert "_abstract_sym_const" not in expr, expr
