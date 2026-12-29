"""Counterexamples show the values the solver gives to unspecified terms.

SMT-LIB does not specify the value of a division by zero, and Kind 2 leaves the
value of a selector unspecified for the other constructors. The solver chooses
one for each model. The streams that the transition system does not have as
variables are computed again for the output of a counterexample, which took
zero for the divisions, with a warning, and did not evaluate the selectors.
They were not consistent with the other streams.
"""

import json

import pytest

from conftest import common_args, kind2_bin, run_kind2


division = """
node main (x, y: {ty}) returns (z: {ty});
var q, r: {ty};
let
  q = x {op} y;
  r = q + {one};
  z = r + {one};
  check "prop" y <> {zero} or z <> {nine};
tel
"""

int_values = {"ty": "int", "zero": "0", "one": "1", "nine": "9"}
real_values = {"ty": "real", "zero": "0.0", "one": "1.0", "nine": "9.0"}

selector = """
datatype D = A (a: int) | B (b: int);
node main (v: D) returns (z: int);
var q, r: int;
let
  q = v.a;
  r = q + 1;
  z = r + 1;
  check "prop" match v with | A(n) : true | B(n) : z <> 9 end;
tel
"""

models = {
    "div": division.format(op="div", **int_values),
    "mod": division.format(op="mod", **int_values),
    "real": division.format(op="/", **real_values),
    "selector": selector,
}

# The dividend is the same at the last two steps, where the quotient must be
# greater than 7 and than 2
two_steps = """
node main (x, y: int) returns (s: int);
var d, e: int;
let
  d = x div y;
  e = d + 1;
  s = 0 -> if pre s = 0 and x = 5 and y = 0 and e > 8 then 1
           else if pre s = 1 and x = 5 and y = 0 and e > 3 then 2 else pre s;
  check "prop" s <> 2;
tel
"""

# A property that holds as a division by zero is a function of the dividend
same_quotient = """
node main (x, y: int) returns (s: int);
var d: int;
let
  d = x div y;
  s = 0 -> if pre s = 0 and x = 5 and y = 0 and d = 7 then 1
           else if pre s = 1 and x = 5 and y = 0 and d = 3 then 2 else pre s;
  check "prop" s <> 2;
tel
"""

# The divisor is a constant, which is bound by a let in the system
constant_divisor = """
node main () returns (s: int);
var x, y, d: int;
let
  x = 5;
  y = 0;
  d = x div y;
  s = 0 -> if pre s = 0 and d = 7 then 1
           else if pre s = 1 and d = 3 then 2 else pre s;
  check "prop" s <> 2;
tel
"""

# Values of other types: the signed machine integer made Kind 2 fail
selector_types = """
type E = enum { Red, Green, Blue };
datatype D = A (a: int, b: bool, r: real, e: E, w: int8) | B (c: int);
node main (d: D) returns (z: int);
var q: int; b: bool; r: real; e: E; w: int8;
let
  q = d.a;
  b = d.b;
  r = d.r;
  e = d.e;
  w = d.w;
  z = q + (if b then 1 else 0) + (if e = Blue then 5 else 0)
      + (if r > 3.0 then 10 else 0) + (if w < (int8 0) then 100 else 0);
  check "prop"
    match d with
    | A(n, m, o, p, s) : true
    | B(n) : z <> 1116 or not b or e <> Blue
    end;
tel
"""

# A chain of locals each used twice by the next, which feeds a division:
# collecting the divisions unfolded the chain into a tree of exponential size
def chain(n):
    lines = [f"  a{i} = if a{i-1} > {i-1} then a{i-1} + 1 else a{i-1} - x;"
             for i in range(1, n + 1)]
    return f"""
node main (x, y: int) returns (z: int);
var b: int; {" ".join(f"a{i}: int;" for i in range(n + 1))}
let
  a0 = x + y;
{chr(10).join(lines)}
  b = x div a{n};
  z = b + 1;
  check "prop" z <> 9;
tel
"""

# A global constraint with a division by an element of a constant array
constant_array_divisor = """
const A: int^3;
const c: subtype { x: int | x div A[0] > 3 };
node main (v: int) returns (z: int);
let
  z = v;
  check "prop" z <> c;
tel
"""


def run(tmp_path, source, engine, *flags):
    path = tmp_path / "model.luce"
    path.write_text(source)
    args = common_args | {"--timeout": "30"}
    arg_list = [arg for pair in args.items() for arg in pair]
    res = run_kind2(
        [kind2_bin, *arg_list, *flags, "--enable", engine, path])
    return res.stdout.decode("utf-8"), res.stderr.decode("utf-8")


def number(value):
    """The value of a number in the JSON output, a fraction if not integer"""
    if isinstance(value, dict):
        return value["num"] / value["den"]
    return value


def counterexample(tmp_path, source, engine):
    """The values of the streams in the counterexample of the property"""
    out, err = run(tmp_path, source, engine, "-json")
    objects = json.loads(out)
    assert not any("Division by zero" in obj.get("value", "")
                   for obj in objects if obj["objectType"] == "log"), out
    prop, = [obj for obj in objects
             if obj["objectType"] == "property" and obj["name"] == "prop"]
    assert prop["answer"]["value"] == "falsifiable", out + err
    return {
        stream["name"]: [value for _, value in stream["instantValues"]]
        for stream in prop["counterExample"][0]["streams"]}


@pytest.mark.parametrize("engine", ["BMC", "IC3QE"])
@pytest.mark.parametrize("model", models)
def test_values(tmp_path, model, engine):
    values = counterexample(tmp_path, models[model], engine)
    q, r, z = ([number(v) for v in values[name]] for name in "qrz")
    assert (q[-1], r[-1], z[-1]) == (7, 8, 9)


@pytest.mark.parametrize("engine", ["BMC", "IC3QE"])
def test_two_steps(tmp_path, engine):
    values = counterexample(tmp_path, two_steps, engine)
    zero_divisions = {}
    for x, y, d, e in zip(*(values[name] for name in "xyde")):
        assert e == d + 1
        if y == 0:
            assert zero_divisions.setdefault(x, d) == d
    assert zero_divisions[5] > 7


@pytest.mark.parametrize("source", [same_quotient, constant_divisor],
                         ids=["variable-divisor", "constant-divisor"])
def test_function_of_the_dividend(tmp_path, source):
    out, err = run(tmp_path, source, "IC3QE")
    assert "Property prop is valid by property directed reachability (QE)" \
        in out + err, out + err


def test_selector_types(tmp_path):
    values = {name: value[-1] for name, value in
              counterexample(tmp_path, selector_types, "BMC").items()}
    assert values["e"] == "Blue" and values["b"]
    assert values["z"] == (
        values["q"] + 1 + 5 + (10 if number(values["r"]) > 3 else 0)
        + (100 if values["w"] < 0 else 0))


@pytest.mark.parametrize("engine", ["BMC", "IC3QE"])
def test_chain(tmp_path, engine):
    values = counterexample(tmp_path, chain(30), engine)
    assert values["z"][-1] == 9 and values["b"][-1] == 8


@pytest.mark.parametrize("engine", ["BMC", "IC3QE"])
def test_constant_array_divisor(tmp_path, engine):
    values = counterexample(tmp_path, constant_array_divisor, engine)
    assert values["z"][-1] == values["c"][-1]
