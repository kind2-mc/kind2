"""An equality between arrays is expanded over the indices for Bitwuzla.

Kind 2 gives Bitwuzla an equality between two arrays with a small bit-vector
index sort as the equalities between their elements at each index,
and those inner equalities in turn when the elements are themselves such
arrays. Bitwuzla 0.9 took a time that tripled with each step of an unrolling
to reason about the equalities between arrays of consecutive states, 16 s for
k-induction to prove a property of a single array of four elements (#1948); it
answers in milliseconds on the expansion. The expansion must keep the meaning
of the equality, which the satisfiable and unsatisfiable queries below check
with Bitwuzla, and with z3 for comparison, also for an index too wide to
expand, and for an equality under a let, whose bound variables have no type:
an equality is expanded if one of its sides has none.
"""

import shutil

import pytest

from conftest import run_kmoxi, query_answer

# Two arrays that keep their values; [init] relates them
system = """
(set-logic QF_ABV)
(define-system main
  :input () :output ((a {sort}) (b {sort})) :local ()
  :init {init}
  :trans (and (= a' a) (= b' b)))
(check-system main
  :input () :output ((a {sort}) (b {sort})) :local ()
  :reachable (rch {reachable}) :query (q (rch)))
"""

# The sort of the arrays and an index into them, at which the queries look
flat = {"index": "#b01", "sort": "(Array (_ BitVec 2) (_ BitVec 4))"}
# 2 x 4 elements: expanded in both dimensions
nested = {
    "index": "#b01",
    "sort": "(Array (_ BitVec 1) (Array (_ BitVec 2) (_ BitVec 4)))",
}
# 2^9 indices: too many to expand
wide = {"index": "#b000000001", "sort": "(Array (_ BitVec 9) (_ BitVec 4))"}


def elem(sort, array):
    """The term for the element of `array` at the index of `sort`"""
    if sort is nested:
        return f"(select (select {array} #b1) {sort['index']})"
    return f"(select {array} {sort['index']})"


def cases_of(sort):
    a_i, b_i = elem(sort, "a"), elem(sort, "b")
    return [
        # Equal arrays have equal elements
        ("eq", "(= a b)", f"(not (= {a_i} {b_i}))", "unsat"),
        ("eq", "(= a b)", f"(= {a_i} #b0011)", "sat"),
        # Different arrays differ somewhere, not necessarily at the index
        ("neq", "(!= a b)", f"(not (= {a_i} {b_i}))", "sat"),
        ("neq", "(!= a b)", f"(= {a_i} {b_i})", "sat"),
        # The disequality as the negation of an equality
        ("not-eq", "(not (= a b))", f"(not (= {a_i} {b_i}))", "sat"),
        # A side bound by a let, and both
        ("let", "(let ((c b)) (= a c))", f"(not (= {a_i} {b_i}))", "unsat"),
        ("let-both", "(let ((c a) (d b)) (= c d))", f"(not (= {a_i} {b_i}))",
         "unsat"),
        ("let-both", "(let ((c a) (d b)) (!= c d))", f"(not (= {a_i} {b_i}))",
         "sat"),
    ]


cases = [
    pytest.param(
        solver, sort, init, reachable, expected,
        id=f"{solver}-{name}-{kind}-{expected}",
    )
    for solver in ["z3", "bitwuzla"]
    for name, sort in [("flat", flat), ("nested", nested), ("wide", wide)]
    for kind, init, reachable, expected in cases_of(sort)
]


@pytest.mark.parametrize("solver, sort, init, reachable, expected", cases)
def test_array_equality(tmp_path, solver, sort, init, reachable, expected):
    if shutil.which(solver) is None:
        pytest.skip(f"{solver} is not installed")

    path = tmp_path / "arrays.moxi"
    path.write_text(
        system.format(init=init, reachable=reachable, sort=sort["sort"])
    )
    stdout, stderr = run_kmoxi(
        path, "--smt_solver", solver, "--enable", "BMC", "--enable", "IND"
    )
    assert query_answer(stdout) == expected, stdout + stderr


# A disequality makes some element differ, which no element at a single index
# can rule out: with every element of a equal to that of b, unreachable
all_equal = """
(set-logic QF_ABV)
(define-system main
  :input () :output ((a (Array (_ BitVec 1) (_ BitVec 4)))
                     (b (Array (_ BitVec 1) (_ BitVec 4)))) :local ()
  :init (!= a b)
  :trans (and (= a' a) (= b' b)))
(check-system main
  :input () :output ((a (Array (_ BitVec 1) (_ BitVec 4)))
                     (b (Array (_ BitVec 1) (_ BitVec 4)))) :local ()
  :reachable (rch (and (= (select a #b0) (select b #b0))
                       (= (select a #b1) (select b #b1))))
  :query (q (rch)))
"""


@pytest.mark.parametrize("solver", ["z3", "bitwuzla"])
def test_array_disequality_all_elements(tmp_path, solver):
    if shutil.which(solver) is None:
        pytest.skip(f"{solver} is not installed")

    path = tmp_path / "arrays.moxi"
    path.write_text(all_equal)
    stdout, stderr = run_kmoxi(
        path, "--smt_solver", solver, "--enable", "BMC", "--enable", "IND"
    )
    assert query_answer(stdout) == "unsat", stdout + stderr
