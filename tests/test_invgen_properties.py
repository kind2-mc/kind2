"""The properties that an invariant generator proves by itself.

A property is proved when a generator communicates it as an invariant. Two
things went wrong:

- An invariant that follows from the transition relation or from invariants
  already known is trivial, and was not communicated even if it was a property.
- The two-state generators do not check the initial state. A property that is
  false only there was reported as valid.
"""

import json
import subprocess

import pytest

from conftest import common_args, kind2_bin, run_timeout

# Both properties follow from the transition relation. In the initial state,
# only the second one holds.
trivial = """
node main(c: bool) returns (x: int);
let
  x = 5 -> if c then 1 else 2;
  check "Pfalse" x < 3;
  check "Ptrue" x > 0;
tel
"""

# The same for a called node, whose properties its instances inherit
trivial_call = """
node sub(c: bool) returns (x: int);
let
  x = 5 -> if c then 1 else 2;
  check "Pfalse" x < 3;
  check "Ptrue" x > 0;
tel
node main(c: bool) returns (y: int);
let
  y = sub(c);
tel
"""

# The property is not trivial, and false only in the initial state
initial = """
node main(c: bool) returns (x: int);
let
  x = 5 -> if pre x = 5 then 1 else pre x;
  check "Pfalse" x < 3;
  check "Ptrue" x > 0;
tel
"""


@pytest.mark.parametrize("engine", ["INVGEN", "INVGENOS"])
@pytest.mark.parametrize("prune", ["true", "false"])
@pytest.mark.parametrize(
    "model", [trivial, trivial_call, initial],
    ids=["trivial", "trivial_call", "initial"],
)
def test_invgen_properties(tmp_path, model, prune, engine):
    path = tmp_path / "model.luce"
    path.write_text(model)
    # Kind 2 stops at the timeout, as Pfalse is left undecided
    args = common_args | {"--timeout": "5"}
    proc = subprocess.run(
        [
            kind2_bin, "-json", *[a for pair in args.items() for a in pair],
            "--invgen_prune_trivial", prune, "--enable", engine, str(path),
        ],
        capture_output=True,
        text=True,
        timeout=run_timeout,
    )
    valid = {
        obj["name"].split(".")[-1]
        for obj in json.loads(proc.stdout)
        if obj.get("objectType") == "property"
        and obj["answer"]["value"] == "valid"
    }
    assert valid == {"Ptrue"}, proc.stdout
