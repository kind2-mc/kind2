"""One subtype obligation per constant defined by an array comprehension.

The declaration of a constant whose definition contains an array comprehension
is removed, and its definition put in its uses: its declared type is then the
only thing left that yields the obligation of a refinement type in it, so a
carrier of that type is declared in its place. The exit code alone cannot tell
a carrier that is checked from one that is vacuous or missing, so the
obligations are pinned down by name here: one per declaration, at the position
of the declaration, and none at all when the declared type carries no
refinement. The text of the obligation names the constant the user wrote, not
the carrier.
"""

import json
import subprocess

import pytest

from conftest import code_to_expected, common_args, kind2_bin, run_timeout

# The constant is global, and its value violates the refinement
global_constant = """
type Nat = subtype { n: int | n >= 0 };
const C: Nat^3 = (0 - i foreach i)^3;
node N(x: int) returns (y: bool);
let
  y = C[1] <= 0;
  --%PROPERTY y;
tel
"""

# The constant is local to a node, whose own constants and assumptions its
# carrier is checked under
local_constant = """
type Nat = subtype { n: int | n >= 0 };
node N(const k: int; x: int) returns (y: bool);
(*@contract assume k >= 0; *)
const C: Nat^3 = (k + i foreach i)^3;
let
  y = C[0] >= 0;
  --%PROPERTY y;
tel
"""

# Each declaration of a chain is removed, and each one keeps an obligation of
# its own over the value it declares
chained_constants = """
type Nat = subtype { n: int | n >= 0 };
const C: Nat^3 = (0 - i foreach i)^3;
const D: Nat^3 = C;
node N(x: int) returns (y: bool);
let
  y = C[1] <= D[1];
  --%PROPERTY y;
tel
"""

# The refinement is in a field of the declared record type
record_field = """
type Nat = subtype { n: int | n >= 0 };
type R = struct { a: Nat^3 };
const C: R = R { a = (0 - i foreach i)^3 };
node N(x: int) returns (y: bool);
let
  y = C.a[1] <= 0;
  --%PROPERTY y;
tel
"""

# A declared type with no refinement in it needs no carrier
no_refinement = """
const C: int^3 = (0 - i foreach i)^3;
node N(x: int) returns (y: bool);
let
  y = C[1] <= 0;
  --%PROPERTY y;
tel
"""

cases = [
    (global_constant, ["SubType[L3C1]"], "falsifiable"),
    (local_constant, ["SubType[L5C1]"], "success"),
    (chained_constants, ["SubType[L3C1]", "SubType[L4C1]"], "falsifiable"),
    (record_field, ["SubType[L4C1]"], "falsifiable"),
    (no_refinement, [], "success"),
]
case_ids = [
    "global_constant",
    "local_constant",
    "chained_constants",
    "record_field",
    "no_refinement",
]


# The declared type of the constant is a type parameter of the node, so
# whether it carries a refinement is only settled once the node is
# instantiated
type_param_refined = """
type Nat = subtype { n: int | n >= 0 };
node Inner<T>(const k: T; x: int) returns (y: bool);
const C: T^3 = (k foreach i)^3;
let
  y = x = x;
tel
node N(x: int) returns (y: bool);
let
  y = Inner@<Nat>(1, x);
  --%PROPERTY y;
tel
"""

# The same node instantiated at a type with no refinement in it
type_param_unrefined = """
node Inner<T>(const k: T; x: int) returns (y: bool);
const C: T^3 = (k foreach i)^3;
let
  y = x = x;
tel
node N(x: int) returns (y: bool);
let
  y = Inner@<int>(0 - 1, x);
  --%PROPERTY y;
tel
"""

# Each instantiation of the node gets the obligation of its own type arguments
type_param_two_instantiations = """
type Nat = subtype { n: int | n >= 0 };
type Neg = subtype { n: int | n < 0 };
node Inner<T>(const k: T; x: int) returns (y: bool);
const C: T^3 = (k foreach i)^3;
let
  y = x = x;
tel
node N(x: int) returns (y: bool);
let
  y = Inner@<Nat>(1, x) and Inner@<Neg>(0 - 1, x);
  --%PROPERTY y;
tel
"""

param_cases = [
    (type_param_refined, "SubType[L4C1]", ["Inner[L10C7].SubType[L4C1]"]),
    (type_param_unrefined, "SubType[L3C1]", []),
    (
        type_param_two_instantiations,
        "SubType[L5C1]",
        ["Inner[L11C7].SubType[L5C1]", "Inner[L11C29].SubType[L5C1]"],
    ),
]
param_case_ids = [
    "type_param_refined",
    "type_param_unrefined",
    "type_param_two_instantiations",
]


def properties(tmp_path, model, result, name="comprehension_const.luce"):
    path = tmp_path / name
    path.write_text(model)
    args = common_args | {"--timeout": "60"}
    arg_list = [arg for pair in args.items() for arg in pair]
    proc = subprocess.run(
        [kind2_bin, "-json", *arg_list, str(path)],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    assert code_to_expected.get(proc.returncode) == result, (
        proc.returncode,
        proc.stdout,
        proc.stderr,
    )
    objs = json.loads(proc.stdout)
    return [obj for obj in objs if obj.get("objectType") == "property"]


def subtype_obligations(tmp_path, model, result):
    return sorted(
        {p["name"] for p in properties(tmp_path, model, result) if "SubType" in p["name"]}
    )


@pytest.mark.parametrize("model,expected,result", cases, ids=case_ids)
def test_one_obligation_per_declaration(tmp_path, model, expected, result):
    subtypes = subtype_obligations(tmp_path, model, result)
    assert subtypes == sorted(expected), subtypes


@pytest.mark.parametrize("model,decl,expected", param_cases, ids=param_case_ids)
def test_one_obligation_per_instantiation(tmp_path, model, decl, expected):
    subtypes = subtype_obligations(tmp_path, model, "success")
    # Only the obligations at the declaration of the constant: the constant
    # parameter its definition reads, and the type of the comprehension once
    # the type arguments are put in, carry obligations at their own positions
    at_declaration = sorted(name for name in subtypes if name.endswith(decl))
    assert at_declaration == sorted(expected), subtypes


# The segment of the generated name of the carrier, which must not reach the
# text of the obligation (see GeneratedIdentifiers.comprehension_const_check)
GENERATED = "gcompck"

# The obligation a removed declaration leaves behind is carried by a generated
# local, invisible by design, but is reported over the constant the user wrote:
# the same text the declaration that survives to the end of the pipeline gets
display_comprehension = """
type Nat = subtype { n: int | n >= 0 };
node N(x: int) returns (y: bool);
const C: Nat^3 = (0 - i foreach i)^3;
let
  y = C[1] <= 0;
  --%PROPERTY y;
tel
"""

display_literal = """
type Nat = subtype { n: int | n >= 0 };
node N(x: int) returns (y: bool);
const C: Nat^3 = [0, 0 - 1, 0 - 2];
let
  y = C[1] <= 0;
  --%PROPERTY y;
tel
"""


def test_obligation_is_reported_over_the_constant(tmp_path):
    def subtype_expr(model, name):
        props = properties(tmp_path, model, "falsifiable", name)
        exprs = [p["expr"] for p in props if "SubType" in p["name"]]
        assert len(exprs) == 1, props
        return exprs[0]

    comprehension = subtype_expr(display_comprehension, "comprehension.luce")
    literal = subtype_expr(display_literal, "literal.luce")
    assert comprehension == literal, (comprehension, literal)
    assert GENERATED not in comprehension, comprehension


# An instantiation at a type whose refinement the value violates. The
# obligation the carrier restored cannot be the only one to fail: the value the
# comprehension copies comes from the constant parameter, whose own obligation
# fails with it, so only the verdict of this obligation tells it was checked
type_param_invalid = """
type Nat = subtype { n: int | n >= 0 };
node Inner<T>(const k: T; x: int) returns (y: bool);
const C: T^3 = (k foreach i)^3;
let
  y = x = x;
tel
node N(x: int) returns (y: bool);
let
  y = Inner@<Nat>(0 - 1, x);
  --%PROPERTY y;
tel
"""


def test_obligation_of_an_instantiation_is_falsified(tmp_path):
    props = properties(tmp_path, type_param_invalid, "falsifiable")
    at_declaration = {
        p["name"]: p.get("answer", {}).get("value")
        for p in props
        if p["name"].endswith("SubType[L4C1]")
    }
    assert at_declaration == {"Inner[L10C7].SubType[L4C1]": "falsifiable"}, props
