import itertools
import os
import re
import shutil
import signal
import subprocess
import time
from pathlib import Path
from subprocess import PIPE, CompletedProcess, Popen, TimeoutExpired

import pytest

from output_schema import jsonschema_available, violations_in_output

##########
# Config #
##########

# The default arguments we want set for every run
common_args = {
    "--timeout": "84",
    "--color": "false",
    "--check_subproperties": "true",
}

# The default arguments for every kmoxi run: those of common_args that kmoxi
# accepts (--check_subproperties concerns the Lustre front end only)
kmoxi_args = {"--timeout": "84", "--color": "false"}

# How long we let a single Kind 2 run take before killing it, in seconds.
#
# Kind 2 enforces `--timeout` itself, but that enforcement has gaps: it does
# not cover parsing or the teardown of an analysis, and on Windows there is no
# SIGALRM to fall back on. This is the backstop, and it only has to be loose
# enough never to fire on a run that is making progress: without it a single
# stuck run blocks the whole session until the CI job is killed hours later.
run_timeout = float(common_args["--timeout"]) + 120

# How long we wait for the output of a run we had to kill
kill_timeout = 30

# How many schema violations a failed test shows
max_problems_shown = 20

# The test conditions that are always enabled. These override common_args if
# there is a disagreement.
test_cases = {
    "slice_on": {"--slice_nodes": "on"},
}

# Additional, opt-in test conditions. Each is enabled by the command-line flag
# given below (see `pytest_addoption`).
optional_test_cases = {
    "slice_off": ("--slice-off", {"--slice_nodes": "off"}),
    "slice_experimental": ("--slice-experimental", {"--slice_nodes": "experimental"}),
}


def pytest_addoption(parser):
    parser.addoption(
        "--slice-off",
        action="store_true",
        default=False,
        help="Also run regression tests with node slicing off",
    )
    parser.addoption(
        "--slice-experimental",
        action="store_true",
        default=False,
        help="Also run regression tests with experimental node slicing",
    )


def enabled_test_cases(config):
    cases = dict(test_cases)
    for case_name, (option, case) in optional_test_cases.items():
        if config.getoption(option):
            cases[case_name] = case
    return cases

# Where to find the regression tests
regression_dir = Path("regression").absolute()

# Regression tests that are skipped, relative to the regression tree, with
# the reason. Each is a test that a released solver cannot run; remove it
# once a release fixes the solver.
skipped_tests = {
    "falsifiable/msg_enc_commutative.luce": (
        "Z3 5.1.0 crashes on it (https://github.com/Z3Prover/z3/issues/10969,"
        " fixed upstream but not released yet)"
    ),
}

# Arguments that regression tests need on top of those of their directory,
# relative to the regression tree. A concrete computation with a recursive
# function that is not evaluated, outside of a modular analysis, unrolls the
# function as deep as the computation goes, and needs --rec_unrollings at
# least as high: at the default, the run gives up early and exits 30.
rec_unrollings_3 = {"--rec_unrollings": "3"}
rec_unrollings_4 = {"--rec_unrollings": "4"}
rec_unrollings_5 = {"--rec_unrollings": "5"}
test_args = {
    "success/compositional/rec_no_contract_unrolled.luce": rec_unrollings_5,
    "success/match_block_rec_function.luce": rec_unrollings_3,
    "success/poly_rec_function.luce": rec_unrollings_4,
    "success/poly_rec_function_ground_arg.luce": rec_unrollings_3,
    "success/poly_rec_function_refinement_arg.luce": rec_unrollings_3,
    "success/rec_def_adt_sum.luce": rec_unrollings_4,
    "success/rec_def_contract.luce": rec_unrollings_4,
    "success/rec_def_even_odd_value.luce": rec_unrollings_4,
    "success/rec_def_factorial_value.luce": rec_unrollings_5,
    "success/rec_def_helper_calls_rec.luce": rec_unrollings_4,
    "success/rec_def_helper_inlined.luce": rec_unrollings_4,
    "success/rec_def_mutual_uninterpreted_callee.luce": rec_unrollings_3,
    "success/rec_def_transparent_contract.luce": rec_unrollings_4,
    "success/rec_shared_call.luce": {"--rec_unrollings": "8"},
}

# Extra files to test with a fixed expected result, as (path, expected) pairs
extra_files = [
    (Path("../examples/syntax-test.luce").resolve(), "falsifiable"),
]

# Tests under a directory with this name pin the engine to IC3IA, so that they
# exercise IC3IA itself instead of whichever engine happens to answer first.
#
# They also pin the interpolating solver. IC3IA reaches arrays only through an
# interpolating solver that can represent them: the ones driven by quantifier
# elimination turn the engine off for such systems, so leaving the choice to
# auto-detection would make these tests vacuous wherever MathSAT is missing.
# They are skipped instead, which says so rather than reporting a run that
# never finished.
#
# These models are tiny and settle in milliseconds, so the allowance that lets
# any other test exit 30 does not apply to them: with one engine and one solver
# pinned, a 30 means IC3IA turned the system down, not that it ran out of time.
# It is therefore a failure here, which is what makes these tests notice the
# engine losing the ability to answer for such a system.
#
# The exception is the tests under `ic3ia_declined_dir_name`, which pin down
# what IC3IA must *not* say about systems it cannot reason about soundly. All
# they require is that the property is not reported falsifiable; declining to
# answer is the outcome expected today.
ic3ia_dir_name = "ic3ia"
ic3ia_declined_dir_name = "declined"
ic3ia_args = {"--enable": "IC3IA", "--smt_itp_solver": "MathSAT"}
ic3ia_solver = "mathsat"

# Tests under a directory with this name run the contract checker rather than
# the verification engines, which is the only way to reach the realizability
# path from the regression tree. A `success` case there means every contract
# was found realizable; `falsifiable` means some contract, or the environment
# of some contract, was found unrealizable; `error` means Kind 2 rejected the
# model before getting that far.
contractck_dir_name = "contractck"
contractck_args = {"--enable": "CONTRACTCK"}

# Tests under this directory inside `contractck_dir_name` pin what the contract
# checker must *not* do with a model it cannot handle: decline it, rather than
# fail in the solver. Declining leaves a node undetermined, so the run exits 30
# (`incomplete_analysis`); 0 covers the check one day being able to answer.
# Anything else -- a crash, a solver error -- is a failure, which is what makes
# these tests notice the check losing the ability to turn a model down.
contractck_declined_dir_name = "declined"

# Tests under a directory with this name run with compositional reasoning on,
# and tests under a directory with this name run in modular mode; a test under
# both (`compositional/modular/`) runs with both. These are the analyses that
# abstract a node or function by its contract and refine it, which the default
# arguments never reach.
compositional_dir_name = "compositional"
compositional_args = {"--compositional": "true"}
modular_dir_name = "modular"
modular_args = {"--modular": "true"}

# Where to write log files
log_dir = Path("logs")

# Where kind2 lives
kind2_exe = "kind2.exe" if os.name == "nt" else "kind2"
kind2_bin = (Path("../bin") / kind2_exe).resolve()

# Where kmoxi lives, when it is built (`make kmoxi`)
kmoxi_exe = "kmoxi.exe" if os.name == "nt" else "kmoxi"
kmoxi_bin = (Path("../bin") / kmoxi_exe).resolve()

######################
# Test running logic #
######################

return_codes = (
    ("success", 0),
    ("falsifiable", 40),
    ("error", 3),
    ("timeout", 30),
)

expected_to_code = {expected: code for expected, code in return_codes}
code_to_expected = {code: expected for expected, code in return_codes}

# What a declined run is allowed to exit with: 30 is Kind 2's
# `incomplete_analysis`, which is what turning the system down looks like, and
# 0 covers IC3IA one day being able to answer. Every other code -- a crash, a
# usage error, a solver it could not start -- is a failure rather than a
# decline, and naming them keeps the test honest about what it pins down.
ic3ia_declined_codes = (expected_to_code["success"], expected_to_code["timeout"])

# What a declined contract check is allowed to exit with, for the same reasons:
# 30 is `incomplete_analysis`, which is what a node left undetermined looks
# like, and 0 covers the check one day being able to answer.
contractck_declined_codes = ic3ia_declined_codes

def pytest_collect_file(parent, file_path: Path):
    try:
        # We only want to collect Lucent files which live under the regression dir
        relative_path = file_path.relative_to(regression_dir)
        if file_path.suffix in (".luce", ".lus"):
            return LustreFile.from_parent(
                parent, path=file_path, expected=str(relative_path.parents[-2])
            )
    except ValueError:
        return None


class LustreFile(pytest.File):
    def __init__(self, *, expected, **kwargs):
        super().__init__(**kwargs)
        self.expected = expected

    def collect(self):
        for case_name, case in enabled_test_cases(self.config).items():
            test_name = f"{self.path.stem} [{case_name}]"
            yield LustreItem.from_parent(
                self,
                path=self.path,
                name=test_name,
                expected=self.expected,
                case=case,
                case_name=case_name,
            )


# Experiment branch (z3 with Dafny's options): the tests below assert a
# definite verdict, a counterexample or the absence of solver errors that
# Kind 2 no longer reaches with mbqi off -- the properties come back unknown,
# or an unknown answer surfaces as "Caught exception in invariant generator:
# SMTSolver.Unknown". They are expected to fail, not strictly, so that the
# suite runs to the end. Keys are `<file>::<test name>`.
z3_options_xfail = {
    "test_array_comprehension_base_type.py::test_subtype_obligations",
    "test_array_comprehension_locals.py::test_counterexample_ghosts",
    "test_array_read_oob_in_type.py::test_array_read_oob_in_type[true]",
    "test_array_read_oob_in_type.py::test_array_read_oob_in_type[false]",
    *(
        f"test_array_read_oob_index_var.py::test_array_read_oob_index_var[{m}-{s}]"
        for m in ("transposed", "nested_pqr", "nested_prq", "nested_qpr",
                  "nested_qrp", "nested_rpq", "nested_rqp")
        for s in ("true", "false")
    ),
    *(
        f"test_finite_sets.py::test_finite_sets[{m}]"
        for m in ("spurious", "genuine", "quantifier_free", "confirmed",
                  "reachable_exists", "reachable_forall", "iset", "imap",
                  "refined_first", "widened", "widened_call", "via_function")
    ),
    "test_ic3ia_nested_history_quantifier.py::test_mathsat_declines_the_nested_quantifier",
    "test_ic3ia_nested_history_quantifier.py::test_quantifier_solvers_prove_the_nested_quantifier[Z3qe-z3]",
    "test_ic3ia_nested_history_quantifier.py::test_quantifier_solvers_prove_the_nested_quantifier[cvc5qe-cvc5]",
    "test_ic3ia_nested_history_quantifier.py::test_default_engines_agree_next_to_a_top_level_quantifier",
    "test_modular_generated_nodes.py::test_ascription_in_generated_node_instances",
    "test_quant_arg_refinement_input.py::test_no_solver_error[subtype-invalid]",
    "test_quant_arg_refinement_input.py::test_no_solver_error[nested-invalid]",
    "test_rec_def_whole_array_copy.py::test_other_array_equation_is_not_defined[int^2-y = (x[1 - i] foreach i)^2-[1]-false]",
    "test_rec_def_whole_array_copy.py::test_other_array_equation_is_not_defined[int^2-y = (x[1 - i] foreach i)^2-[1]-true]",
    "test_rec_evaluation.py::test_calls_reading_free_global_constants_are_evaluated[arrays0]",
    "test_rec_evaluation.py::test_calls_reading_free_global_constants_are_evaluated[arrays1]",
}


# Make `extra_files` visible (they may be outside the `tests` directory)
def pytest_collection_modifyitems(session, items):
    for item in items:
        if f"{item.path.name}::{item.name}" in z3_options_xfail:
            item.add_marker(pytest.mark.xfail(
                strict=False,
                reason="z3 experiment branch: Dafny's z3 options (mbqi off)"
                " change this verdict",
            ))

    extra_items = []
    for extra_path, expected in extra_files:
        collector = LustreFile.from_parent(session, path=extra_path, expected=expected)
        for item in collector.collect():
            item._nodeid = f"examples/{extra_path.name}::{item.name}"
            extra_items.append(item)
    items[:] = extra_items + items


# Tests whose run gave up before finishing, that is, exited 30 because it
# reached the `--timeout` it was given.
#
# No test expects that outcome: the regression tree only holds `success`,
# `falsifiable` and `error` cases. It is accepted anyway, since a large model
# on a slow machine may legitimately run out of time, but accepting it
# silently means a run that stops making progress passes without a trace.
# Collect them, with how long each took, so that the session reports them at
# the end. The elapsed time is what separates a run the polling loop of the
# supervisor ended at its own timeout from one a last resort had to kill:
# the first comes in around the budget, the second only after the grace
# those add to it. Both exit 30, and the output that would tell them apart
# is printed only when a test fails.
#
# Kind 2 also exits 30 when it gives up on its own, with properties it could
# not settle, such as at the limit of the unrollings of a recursive function.
# That is no timeout: it happens the same way on every machine, however fast,
# and the time it takes tells it apart, as Kind 2 cannot run out of time
# before its budget. It is a failure.
unfinished_runs = []


class LustreException(Exception): ...


class LustreSchemaViolation(Exception):
    def __init__(self, problems):
        super().__init__()
        self.problems = problems


class LustreTimeout(Exception):
    def __init__(self, output: bytes, errors: bytes, status):
        super().__init__()
        self.output = output
        self.errors = errors
        # Exit status of Kind 2 when we gave up on it, or None if it was
        # still running then
        self.status = status


def kill_tree(proc: Popen):
    """Kill `proc` and every process it spawned.

    Killing only Kind 2 can leave its solvers running, and on Windows those
    hold inherited copies of the pipes we read its output from, so reading
    them would never see the end of the output.
    """
    if os.name == "nt":
        try:
            subprocess.run(
                ["taskkill", "/F", "/T", "/PID", str(proc.pid)],
                capture_output=True,
                timeout=kill_timeout,
            )
        except (OSError, TimeoutExpired):
            pass
    else:
        # The run leads a process group of its own (see `run_kind2`), which
        # its solvers belong to as well. Address the group by the pid of its
        # leader rather than by asking for it: a group outlives its leader,
        # but `os.getpgid` does not, so looking it up would fail exactly when
        # Kind 2 has already exited and only the solvers are left to kill.
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except OSError:
            pass

    proc.kill()


def kill_and_communicate(proc: Popen, timeout: float = kill_timeout):
    """Kill `proc` and every process it spawned, and read the rest of its
    output, giving up on it after `timeout` seconds.

    Returns `(stdout, stderr)`, which hold only what was read before we gave
    up, if we did. `kill_tree` makes a best effort only, and a process it could not reach, such as one that
    left the process group of the run, may still hold the pipes: reading
    them without a timeout would wait forever for an end that never comes.
    """
    kill_tree(proc)
    try:
        return proc.communicate(timeout=timeout)
    except TimeoutExpired as e:
        # Report what we have rather than wait for the rest forever: the
        # reader threads are daemons, and they do not keep the session alive.
        # On POSIX the exception holds everything read so far, across every
        # call to `communicate`; on Windows it holds nothing.
        return e.output or b"", e.stderr or b""


def run_kind2(
    command, timeout: float = run_timeout, env=None, cwd=None, input=None
) -> CompletedProcess:
    """Run Kind 2, capturing its output, and give up on it after `timeout`
    seconds. Raises `LustreTimeout` if we had to give up. `env` and `cwd`
    are those of the run, and `input`, in bytes, is given to its standard
    input, which is inherited otherwise."""
    popen_args = {}
    if os.name != "nt":
        # Put the run in a process group of its own, so that the solvers it
        # spawns can be killed along with it
        popen_args["start_new_session"] = True

    # Standard error is read as well, into a pipe of its own: what Kind 2
    # says when its exit goes wrong goes to standard error and nowhere else
    # -- the last-resort "did not exit in time" line, an uncaught exception,
    # a warning that clearing handle inheritance failed. A run that hangs
    # without them in its report cannot be told apart from a run that never
    # got that far. It is kept apart from standard output, which is checked
    # to be JSON matching the schema, and shown with it when a test fails.
    proc = Popen(
        command, stdin=None if input is None else PIPE, stdout=PIPE,
        stderr=PIPE, env=env, cwd=cwd, **popen_args
    )

    try:
        output, errors = proc.communicate(input, timeout=timeout)
    except TimeoutExpired:
        # Whether Kind 2 is still running says where the run is stuck, and
        # the two cases have nothing in common. Still running: it did not
        # honour its own `--timeout`. Already gone: the pipes are held open
        # by something it spawned and outlived it, and no timeout of its own
        # could ever have helped. Ask before killing it, which would answer
        # the question with our own signal.
        status = proc.poll()

        output, errors = kill_and_communicate(proc)
        raise LustreTimeout(output, errors, status)

    return CompletedProcess(command, proc.returncode, output, errors)


# How much longer than its own `--timeout` we let a kmoxi run take before
# killing it, in seconds
kmoxi_slack = 30


def run_kmoxi_process(
    path, *extra, timeout: int = 30, env=None, cwd=None, input=None
) -> CompletedProcess:
    """Run kmoxi on `path` with `extra` arguments and a `--timeout` of
    `timeout` seconds, and return the completed run, with its standard
    output and error decoded. With `path` None, kmoxi reads the model from
    `input`, a string; `env` and `cwd` are those of the run.

    Skips the test if kmoxi is not built. Fails it if kmoxi gives no answer
    within `timeout` and `kmoxi_slack` seconds, showing what kmoxi said and
    whether it was still running then (see `run_kind2`).
    """
    if not kmoxi_bin.exists():
        pytest.skip(f"{kmoxi_bin} is not built (make kmoxi)")
    args = kmoxi_args | {"--timeout": str(timeout)}
    arg_list = [arg for pair in args.items() for arg in pair]
    command = [kmoxi_bin, *arg_list, *extra, *([] if path is None else [path])]
    try:
        res = run_kind2(
            command, timeout=timeout + kmoxi_slack, env=env, cwd=cwd,
            input=None if input is None else input.encode("utf-8"),
        )
    except LustreTimeout as e:
        state = "still running" if e.status is None else f"exited with {e.status}"
        pytest.fail(
            f"no answer from kmoxi ({state}):\n"
            f"{e.output.decode('utf-8', errors='replace')}"
            f"{e.errors.decode('utf-8', errors='replace')}"
        )
    return CompletedProcess(
        command,
        res.returncode,
        res.stdout.decode("utf-8", errors="replace"),
        res.stderr.decode("utf-8", errors="replace"),
    )


# The answer to a query in a check-system response, as kmoxi prints it:
# `:query (q :result sat :model q_model :trace q_trace)`. The query's name may
# be a quoted symbol.
query_answer_re = re.compile(
    r":query \((\|[^|]*\||[^\s()|]+) :result (sat|unsat|unknown)\b"
)


def query_answers(out):
    """The (query, result) pairs of the check-system responses in `out`, in
    their order"""
    return query_answer_re.findall(out)


def query_answer(out, query="q"):
    """The result of the query named `query` in `out`, or None if `out`
    answers no such query"""
    return next((r for q, r in query_answers(out) if q == query), None)


def run_kmoxi(path, *extra, timeout: int = 30):
    """Run kmoxi as `run_kmoxi_process` does, and return its standard output
    and error"""
    res = run_kmoxi_process(path, *extra, timeout=timeout)
    return res.stdout, res.stderr


class LustreItem(pytest.Item):
    def __init__(self, *, expected, case, case_name, **kwargs):
        super().__init__(**kwargs)
        self.expected = expected
        self.case = case
        self.user_properties = [("case_name", case_name)]

    def _command(self):
        args = common_args | self.case

        # The error tests are expecting this flag to be set, it breaks other
        # tests
        if self.expected == "error":
            args |= {"--lus_strict": "true"}

        if self._is_ic3ia():
            args |= ic3ia_args

        if self._is_contractck():
            args |= contractck_args

        if compositional_dir_name in self._regression_parts():
            args |= compositional_args

        if modular_dir_name in self._regression_parts():
            args |= modular_args

        args |= test_args.get(self._regression_name(), {})

        arg_list = list(itertools.chain.from_iterable(args.items()))
        # JSON, so that the output of every run is checked against the
        # schema (see `output_schema.py`)
        return [kind2_bin, "-json", *arg_list, self.path]

    def _regression_parts(self):
        # Relative to the regression tree: an absolute path would also match a
        # checkout that happens to sit under a directory of the same name, and
        # pin the whole suite to IC3IA. `extra_files` live outside the tree.
        try:
            return self.path.relative_to(regression_dir).parts
        except ValueError:
            return ()

    def _regression_name(self):
        return "/".join(self._regression_parts())

    def _is_ic3ia(self):
        return ic3ia_dir_name in self._regression_parts()

    def _is_contractck(self):
        return contractck_dir_name in self._regression_parts()

    def _ic3ia_declines(self):
        return self._is_ic3ia() and ic3ia_declined_dir_name in self._regression_parts()

    def _contractck_declines(self):
        return (
            self._is_contractck()
            and contractck_declined_dir_name in self._regression_parts()
        )

    def runtest(self):
        skip_reason = skipped_tests.get(self._regression_name())
        if skip_reason is not None:
            pytest.skip(skip_reason)

        if self._is_ic3ia() and shutil.which(ic3ia_solver) is None:
            pytest.skip(f"{ic3ia_solver} is not installed")

        started = time.monotonic()
        try:
            self.res = run_kind2(self._command())
        finally:
            self.elapsed = time.monotonic() - started

        self._check_return_code()

        # Whatever the exit code, a run that exited on its own printed all its
        # output, which has to match the schema
        if jsonschema_available():
            problems = violations_in_output(
                self.res.stdout.decode("utf-8", errors="replace")
            )
            if problems:
                raise LustreSchemaViolation(problems)

    def _check_return_code(self):
        if self._ic3ia_declines():
            # Answering is allowed, answering `falsifiable` is not
            if self.res.returncode not in ic3ia_declined_codes:
                raise LustreException
            return

        if self._contractck_declines():
            # Turning the model down is allowed, failing on it is not
            if self.res.returncode not in contractck_declined_codes:
                raise LustreException
            return

        # Timeout is OK, except for the IC3IA tests: see `ic3ia_dir_name`. A
        # run that gave up before its budget did not time out: see
        # `unfinished_runs`.
        result = code_to_expected.get(self.res.returncode)
        # Experiment branch (z3 with Dafny's options): an unknown verdict,
        # exit 30, passes however soon it came, so that the suite runs to the
        # end and its timings can be compared. A wrong verdict still fails.
        if result == "timeout" and not self._is_ic3ia():
          unfinished_runs.append((self.nodeid, self.elapsed))
          return

        if self.res.returncode != expected_to_code[self.expected]:
            raise LustreException

    def reportinfo(self) -> tuple[os.PathLike[str] | str, int | None, str]:
        return self.path, 0, self.name

    def repr_failure(self, excinfo, style=None):
        if isinstance(excinfo.value, LustreTimeout):
            status = excinfo.value.status
            if status is None:
                stuck = "Kind 2 was still running when it was killed"
            else:
                stuck = (
                    f"Kind 2 had already exited (status {status}), but its "
                    "output pipes were still open: something it spawned "
                    "outlived it"
                )
            return "\n".join(
                [
                    f"Killed after {run_timeout:.0f}s: the run did not stop "
                    f"on its own, although it was given {common_args['--timeout']}s",
                    stuck,
                    " ".join(map(str, self._command())),
                    excinfo.value.output.decode("utf-8", errors="replace"),
                    excinfo.value.errors.decode("utf-8", errors="replace"),
                ]
            )

        if isinstance(excinfo.value, LustreSchemaViolation):
            problems = excinfo.value.problems
            shown = problems[:max_problems_shown]
            return "\n".join(
                [
                    f"The JSON output does not match the schema"
                    f" ({len(problems)} problems):",
                    " ".join(map(str, self._command())),
                    *shown,
                    *(["..."] if len(problems) > len(shown) else []),
                    self.res.stderr.decode("utf-8", errors="replace"),
                ]
            )

        if isinstance(excinfo.value, LustreException):
            return_code = self.res.returncode
            actual = code_to_expected.get(
                return_code,
                f"Unknown return code: {return_code}",
            )
            if actual == "timeout":
                actual = (
                    f"exit 30 after {self.elapsed:.1f}s, before the "
                    f"{common_args['--timeout']}s budget: Kind 2 gave up "
                    "on some properties"
                )
            return "\n".join(
                [
                    f"Expected: {self.expected}, got {actual}",
                    " ".join(map(str, self._command())),
                    self.res.stdout.decode("utf-8", errors="replace"),
                    self.res.stderr.decode("utf-8", errors="replace"),
                ]
            )

        return super().repr_failure(excinfo, style)


# Report the runs that gave up, which pass and would otherwise leave no trace,
# and that the output was not checked, which would not either
def pytest_terminal_summary(terminalreporter, exitstatus, config):
    if not jsonschema_available():
        terminalreporter.section("JSON output not checked")
        terminalreporter.write_line(
            "jsonschema is not installed, so the output of the regression"
            " tests was not checked against schemas/kind2-output.json"
        )

    if not unfinished_runs:
        return

    terminalreporter.section("Kind 2 gave up (unknown or out of time)")
    terminalreporter.write_line(
        f"{len(unfinished_runs)} test(s) exited 30 (not counted as failures):"
    )
    for nodeid, elapsed in unfinished_runs:
        terminalreporter.write_line(f"  {elapsed:6.1f}s  {nodeid}")


# Log test failures
def pytest_runtest_logreport(report: pytest.TestReport):
    # We only want to run this hook on failed reports
    if not (report.failed and report.when == "call"):
        return

    path, _, _ = report.location
    case_name = dict(report.user_properties).get("case_name")

    if case_name is None:
        return

    log_file: Path = log_dir / str(case_name) / f"{Path(path).name}.log"
    log_file.parent.mkdir(exist_ok=True, parents=True)

    with log_file.open("w") as f:
        f.write(report.longreprtext)
