"""The certificate of an invariant found by the invariant generator includes
the other invariants of the step query that proved it.

The step query assumes all its candidates together, so an invariant it finds
is inductive only together with the others. The trivial ones, those the
transition relation implies, are pruned from what is communicated, but not
from the induction. Each invariant was certified by itself, at k = 1: here
`x >= 0.0` holds at the next state only if `d >= 0.0` held at the current
one, which is trivial and was dropped. The conjunction of the certificates
was then not 1-inductive, and certification failed with
"[Certification] simplification of inductive invariant went over bound 1"
(#1929, on ccp17 and ccp20 of the FMCAD08 benchmarks).

The assertions put more than ten terms in the class of `true`, so that its
members are checked as candidates on their own rather than as equalities
among them: an equality between `x >= 0.0` and `d >= 0.0` would have carried
the latter.
"""

import json

from conftest import common_args, kind2_bin, run_kind2

model = """
node N(s: real; i1, i2, i3, i4, i5, i6, i7, i8, i9, i10: bool)
returns (ok: bool);
var x, d: real;
let
  d = 0.0 -> pre (if s < 0.0 then 0.0 else s);
  x = 0.0 -> pre x + pre d;
  ok = x >= 0.0;
  check ok;
  assert d >= 0.0 or i1;
  assert d >= 0.0 or i2;
  assert d >= 0.0 or i3;
  assert d >= 0.0 or i4;
  assert d >= 0.0 or i5;
  assert d >= 0.0 or i6;
  assert d >= 0.0 or i7;
  assert d >= 0.0 or i8;
  assert d >= 0.0 or i9;
  assert d >= 0.0 or i10;
tel
"""


def test_invgen_certificate_includes_batch(tmp_path):
    path = tmp_path / "model.luce"
    path.write_text(model)
    out_dir = tmp_path / "out"
    # The one-state Boolean invariant generator alone, which proves the
    # property with the invariants of a single step query
    args = common_args | {
        "--enable": "INVGENOS",
        "--certif": "true",
        "--output_dir": str(out_dir),
    }
    arg_list = [arg for pair in args.items() for arg in pair]
    proc = run_kind2([kind2_bin, "-json", *arg_list, str(path)])
    objs = json.loads(proc.stdout)
    answers = {
        obj["name"]: obj["answer"]["value"]
        for obj in objs
        if obj.get("objectType") == "property"
    }
    assert set(answers.values()) == {"valid"}, answers
    errors = [
        obj["value"]
        for obj in objs
        if obj.get("objectType") == "log"
        and obj.get("level") in ("error", "fatal")
    ]
    assert errors == [], errors
    cert = out_dir / "certif" / "certificate.smt2"
    assert cert.is_file() and cert.stat().st_size > 0, list(out_dir.rglob("*"))
