"""Equalities between small arrays are rewritten for Bitwuzla.

Bitwuzla 0.9 took a time that tripled with each step of an unrolling on the
transition mem' = ite(w, store(mem, 1, 1), mem) of a single array of four
elements: 16 s for k-induction to prove the unsatisfiable query of
test_moxi_const_array_eq.py (#1948). It does not support an equality with a
constant array under Boolean structure either, and answers unknown.

Kind 2 gives Bitwuzla an equality between arrays of at most 256 elements with
an if-then-else as an argument with the if-then-else lifted above it, and the
equalities in its branches, and those with a constant array, as the
equalities between the elements at each index. That holds for an equality of
several arguments and for a distinct, which the MoXI front end keeps as they
are. Other equalities between arrays, such as a' = a, are kept: Bitwuzla is
faster on them as they are.

The rewriting must keep the meaning of the equalities, which the satisfiable
and unsatisfiable queries below check with Bitwuzla, and with z3 for
comparison, for arrays of arrays, for an index too wide to rewrite, and under
a let, whose bound variables have no type: an equality is rewritten if one of
its arguments has none.
"""

import shutil

import pytest

from conftest import run_kmoxi, query_answer

# Two arrays that keep their values, and a free Boolean p; [init] relates
# the arrays
system = """
(set-logic QF_ABV)
(define-system main
  :input () :output ((p Bool) (a {sort}) (b {sort})) :local ()
  :init {init}
  :trans (and (= p' p) (= a' a) (= b' b)))
(check-system main
  :input () :output ((p Bool) (a {sort}) (b {sort})) :local ()
  :reachable (rch {reachable}) :query (q (rch)))
"""

# The sort of the arrays, an index into them, at which the queries look, and
# a constant array of the sort with the element #b0101
flat = {
    "index": "#b01",
    "sort": "(Array (_ BitVec 2) (_ BitVec 4))",
    "const": "((as const (Array (_ BitVec 2) (_ BitVec 4))) #b0101)",
}
# 2 x 4 elements: rewritten in both dimensions
nested = {
    "index": "#b01",
    "sort": "(Array (_ BitVec 1) (Array (_ BitVec 2) (_ BitVec 4)))",
    "const": "((as const (Array (_ BitVec 1) (Array (_ BitVec 2) (_ BitVec 4))))"
    " ((as const (Array (_ BitVec 2) (_ BitVec 4))) #b0101))",
}
# 2^9 indices: too many to rewrite
wide = {
    "index": "#b000000001",
    "sort": "(Array (_ BitVec 9) (_ BitVec 4))",
    "const": "((as const (Array (_ BitVec 9) (_ BitVec 4))) #b0101)",
}


def elem(sort, array):
    """The term for the element of `array` at the index of `sort`"""
    if sort is nested:
        return f"(select (select {array} #b1) {sort['index']})"
    return f"(select {array} {sort['index']})"


def same(sort, array):
    """A term equal to `array`, an if-then-else of two different terms"""
    i = "#b1" if sort is nested else sort["index"]
    return f"(ite p {array} (store {array} {i} (select {array} {i})))"


def cases_of(sort):
    a_i, b_i = elem(sort, "a"), elem(sort, "b")
    differ = f"(not (= {a_i} {b_i}))"
    b_ite, c_ite, d_ite = same(sort, "b"), same(sort, "c"), same(sort, "d")
    const = sort["const"]
    return [
        # Equal arrays have equal elements
        ("eq", f"(= a {b_ite})", differ, "unsat"),
        ("eq", f"(= a {b_ite})", f"(= {a_i} #b0011)", "sat"),
        ("eq-3", f"(= a b {b_ite})", differ, "unsat"),
        # Different arrays differ somewhere, not necessarily at the index
        ("neq", f"(!= a {b_ite})", differ, "sat"),
        ("neq", f"(!= a {b_ite})", f"(= {a_i} {b_i})", "sat"),
        ("not-eq", f"(not (= a {b_ite}))", differ, "sat"),
        ("distinct", f"(distinct a {b_ite})", f"(= {a_i} {b_i})", "sat"),
        ("not-distinct", f"(not (distinct a {b_ite}))", differ, "unsat"),
        # A constant array, also as an equality of three arguments
        ("const", f"(= a {const})", f"(not (= {a_i} #b0101))", "unsat"),
        ("const-3", f"(= a b {const})", differ, "unsat"),
        ("const-3", f"(= a {const} {const})", f"(= {a_i} #b0101)", "sat"),
        # An argument bound by a let, and all of them
        ("let", f"(let ((c b)) (= a {c_ite}))", differ, "unsat"),
        ("let-all", f"(let ((c a) (d b)) (= c {d_ite}))", differ, "unsat"),
        ("let-all", f"(let ((c a) (d b)) (!= c {d_ite}))", differ, "sat"),
    ]


def answer(solver, sort, kind, expected):
    """The answer of `solver`: Bitwuzla cannot prove a query unsatisfiable
    with an equality with a constant array too wide to rewrite, as on main"""
    if solver == "bitwuzla" and sort is wide and kind.startswith("const"):
        return "unknown" if expected == "unsat" else expected
    return expected


cases = [
    pytest.param(
        solver, sort, init, reachable, answer(solver, sort, kind, expected),
        id=f"{solver}-{name}-{kind}-{expected}",
    )
    for solver in ["z3", "bitwuzla"]
    for name, sort in [("flat", flat), ("nested", nested), ("wide", wide)]
    for kind, init, reachable, expected in cases_of(sort)
]


def check(tmp_path, solver, model, expected):
    if shutil.which(solver) is None:
        pytest.skip(f"{solver} is not installed")

    path = tmp_path / "arrays.moxi"
    path.write_text(model)
    # An unknown answer comes at the timeout
    stdout, stderr = run_kmoxi(
        path, "--smt_solver", solver, "--enable", "BMC", "--enable", "IND",
        timeout=2 if expected == "unknown" else 10,
    )
    assert query_answer(stdout) == expected, stdout + stderr


@pytest.mark.parametrize("solver, sort, init, reachable, expected", cases)
def test_array_equality(tmp_path, solver, sort, init, reachable, expected):
    model = system.format(init=init, reachable=reachable, sort=sort["sort"])
    check(tmp_path, solver, model, expected)


# A disequality makes some element differ, which no element at a single index
# can rule out: with every element of a equal to that of b, unreachable
all_equal = """
(set-logic QF_ABV)
(define-system main
  :input () :output ((p Bool) (a (Array (_ BitVec 1) (_ BitVec 4)))
                     (b (Array (_ BitVec 1) (_ BitVec 4)))) :local ()
  :init (!= a (ite p b (store b #b0 (select b #b0))))
  :trans (and (= p' p) (= a' a) (= b' b)))
(check-system main
  :input () :output ((p Bool) (a (Array (_ BitVec 1) (_ BitVec 4)))
                     (b (Array (_ BitVec 1) (_ BitVec 4)))) :local ()
  :reachable (rch (and (= (select a #b0) (select b #b0))
                       (= (select a #b1) (select b #b1))))
  :query (q (rch)))
"""


@pytest.mark.parametrize("solver", ["z3", "bitwuzla"])
def test_array_disequality_all_elements(tmp_path, solver):
    check(tmp_path, solver, all_equal, "unsat")


def many_arrays(n):
    """A model with `n` arrays of 256 elements that keep their values, and a
    counter whose k-induction counterexample repeats a state, so that
    k-induction compresses it"""
    sort = "(Array (_ BitVec 8) (_ BitVec 32))"
    arrays = " ".join(f"(a{j} {sort})" for j in range(n))
    frame = " ".join(f"(= a{j}' a{j})" for j in range(n))
    signature = (
        f":input ((w Bool)) :output ((z (_ BitVec 2)) {arrays}) :local ()"
    )
    return f"""
(set-logic QF_ABV)
(define-system main {signature}
  :init (= z #b00)
  :trans (and (= z' (ite (= z #b10) (ite w #b11 #b10) z)) {frame}))
(check-system main {signature}
  :reachable (rch (= z #b11)) :query (q (rch)))
"""


@pytest.mark.parametrize("solver", ["z3", "bitwuzla"])
def test_many_large_arrays(tmp_path, solver):
    # Expanding every equality between arrays, and every array that the path
    # compression of k-induction passes, made Bitwuzla answer unknown after
    # 60 s on 50 arrays, rather than in 0.05 s
    check(tmp_path, solver, many_arrays(50), "unsat")
