"""The certificate kmoxi prints for a query is k-inductive on its own.

The certificate an engine attaches to a property it proves is relative to
the invariants of the system, which the engine may have assumed: k-induction
and 2-induction attached `(k, p)` to a property p they proved with the help
of invariants found by invariant generation. kmoxi printed it as the
certificate of the query, `:inv @r :k 2` below, which is not 2-inductive:
from a state with x = -1, unreachable but not ruled out by the certificate,
x = 1 is reached in one step. kmoxi now merges the certificate of the query
with those of the invariants of the system, as for the certificate of the
whole system.

The invariant printed is checked with z3 to be k-inductive in the extended
system of the check, in which @r is true initially and is the negation of
the reachability condition in the state before.
"""

import re
import shutil
import subprocess

import pytest

from conftest import run_kmoxi

model = """(set-logic QF_LIA)
(define-system main :input ((i Int)) :output ((x Int)) :local ()
  :init (= x 0) :trans (= x' (+ x (ite (> i' 0) 2 0))))
(check-system main :input ((i Int)) :output ((x Int)) :local ()
  :reachable (r (= x 1)) :query (q (r)))
"""


def at(inv, j):
    """`inv` in the state `j` of an unrolling"""
    return re.sub(r"@r\b", f"r{j}", re.sub(r"\bx\b", f"x{j}", inv))


def unrolling(k):
    """The declarations of states 0 to `k` and the transitions between them"""
    decls = "".join(
        f"(declare-const x{j} Int)(declare-const r{j} Bool)"
        f"(declare-const i{j} Int)"
        for j in range(k + 1)
    )
    trans = "".join(
        f"(assert (= x{j} (+ x{j-1} (ite (> i{j} 0) 2 0))))"
        f"(assert (= r{j} (not (= x{j-1} 1))))"
        for j in range(1, k + 1)
    )
    return decls + trans


def z3(script):
    res = subprocess.run(
        ["z3", "-in"], input=script, capture_output=True, text=True, timeout=60
    )
    return res.stdout.strip()


@pytest.mark.skipif(shutil.which("z3") is None, reason="z3 is not installed")
@pytest.mark.parametrize("engine", ["IND2", "IND"])
def test_certificate_is_inductive(tmp_path, engine):
    path = tmp_path / "model.moxi"
    path.write_text(model)
    out, err = run_kmoxi(
        path, "--enable", "BMC", "--enable", engine, "--enable", "INVGENOS"
    )
    # A long certificate is broken across lines
    out = re.sub(r"\s+", " ", out)
    assert ":query (q :result unsat :certificate q_cert)" in out, out + err
    m = re.search(r":certificate \(q_cert :inv (.*) :k (\d+)\)", out)
    assert m, out + err
    inv, k = m.group(1), int(m.group(2))
    states = " ".join(at(inv, j) for j in range(k))
    # Base: the first k states from an initial state satisfy it
    base = (
        unrolling(k - 1)
        + "(assert (= x0 0))(assert r0)"
        + f"(assert (not (and {states} true)))(check-sat)"
    )
    assert z3(base) == "unsat", out
    # Step: k states satisfying it are followed by one that does
    step = (
        unrolling(k)
        + "".join(f"(assert {at(inv, j)})" for j in range(k))
        + f"(assert (not {at(inv, k)}))(check-sat)"
    )
    assert z3(step) == "unsat", out
