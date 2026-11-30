#!/usr/bin/env python3
"""Bounded, optional Spacer experiment for the exact two-counter recurrence.

No outcome from this script is a Lean proof. SAT needs a separately checked
finite witness; UNSAT needs independent validation of the proposed invariant.
Timeouts, exceptions, and retained covers are not safety certificates.

Optional dependency used for the recorded experiment: z3-solver==5.4.1.0.
From the repository root, with that package installed in the active Python:

    python proofs/LucysMoonlight/spacer_search.py --suite full --output /tmp/lucy-spacer-full
    python proofs/LucysMoonlight/spacer_search.py --suite controls --internal-seconds 5 --external-seconds 6 --output /tmp/lucy-spacer-controls
    python proofs/LucysMoonlight/spacer_search.py --suite ground --output /tmp/lucy-spacer-ground

The last command needs no Z3 installation. Use a new output directory for each
run. The full suite preserves the original clause/case order. Exact solver
answers and timings may vary across machines. The historical experiment is
preserved separately in spacer_results.json and is not rerun by reading it.

Linux/POSIX execution is required for RLIMIT_AS. A parent process enforces an
external wall-clock timeout (default 120 seconds); the worker shares a smaller
query deadline (default 110 seconds) and has a 2 GiB address-space limit.
Z3's timeout is cooperative; the parent kills the worker if necessary.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

from search import step


PINNED_Z3_VERSION = "5.4.1.0"
FULL_CASES = (
    ("immediate_halt", (1, 1), None, 2, "sat"),
    ("halting_30", (30, 8), None, 8, "sat"),
    ("safe_30_16", (30, 8), 16, 5, "unsat"),
    ("halting_30_17", (30, 8), 17, 5, "sat"),
    ("safe_blank_11", (0, 0), 11, 5, "unsat"),
    ("halting_12", (12, 8), None, 10, "sat"),
)
CONTROL_CASES = (
    ("zero_step_control", (1, 1), 0, 2, "unsat"),
    ("one_step_safe_control", (0, 0), 1, 2, "unsat"),
)


def ground_successors(a: int, b: int) -> list[tuple[int, int]]:
    """Ground arithmetic transcription of the seven live Horn clauses."""
    q, r = divmod(b, 3)
    out = []
    if a >= 1 and r == 0:
        out.append((a - 1, 8*q + 6))
    if a >= 2 and r == 1:
        out.append((a - 2, 8*q + 16))
    if a >= 2 and r == 2:
        out.append((a - 2, 8*q + 22))
    if a == 0 and r == 0:
        out.append((2*q, 8))
    if a == 0 and r == 1:
        out.append((0, 8*q + 5))
    if a == 0 and r == 2:
        out.append((0, 8*q + 5))
    if a == 1 and r == 2:
        out.append((2*q + 4, 8))
    return out


def check_ground_cases(output: Path) -> dict:
    """Compare the clause cases to search.step, including finite halt traces.

    This bounded check is not a proof of the symbolic encoding for all inputs.
    The JSON trace format matches the original experiment's witness hashes.
    """
    for a in range(6):
        for b in range(12):
            expected = step((a, b))
            if ground_successors(a, b) != ([] if expected is None else [expected]):
                raise AssertionError((a, b, "live clause mismatch"))
            if (expected is None) != (a == 1 and b % 3 == 1):
                raise AssertionError((a, b, "Bad clause mismatch"))
    witnesses = []
    for start in ((30, 8), (12, 8)):
        state, trace = start, [start]
        for index in range(10000):
            following = step(state)
            if following is None:
                if state[0] != 1 or state[1] % 3 != 1:
                    raise AssertionError("incorrect halting fixture")
                break
            if ground_successors(*state) != [following]:
                raise AssertionError("fixture clause mismatch")
            state = following
            trace.append(state)
        else:
            raise AssertionError("finite fixture exceeded its 10000-step budget")
        path = output / f"witness_{start[0]}.json"
        path.write_text(json.dumps(trace) + "\n")
        witnesses.append({
            "start": start, "halt_after_macro_steps": index + 1,
            "last_a": state[0], "last_b_mod3": state[1] % 3,
            "last_b_bits": state[1].bit_length(), "file": path.name,
            "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        })
    return {"ground_grid_states": 72, "concrete_witnesses": witnesses}


def build_fixedpoint(z3, name: str, start: tuple[int, int],
                     horizon: int | None, timeout_ms: int):
    """Exactly seven live cases, one initial fact, and the halting clause.

    A bounded horizon h means a halt transition occurs within h transitions;
    the clock guard also applies to Bad, so horizon zero cannot report a halt.
    Quotient variables are explicitly nonnegative, ensuring natural counters.
    """
    fp = z3.Fixedpoint()
    fp.set(engine="spacer", timeout=timeout_ms)
    fp.set(**{"spacer.validate_lemmas": True})
    sorts = [z3.IntSort(), z3.IntSort()]
    if horizon is not None:
        sorts.append(z3.IntSort())
    reach = z3.Function("Reach_" + name, *sorts, z3.BoolSort())
    bad = z3.Function("Bad_" + name, z3.BoolSort())
    fp.register_relation(reach, bad)
    a, q, t = z3.Ints(f"a_{name} q_{name} t_{name}")
    fp.declare_var(a, q, t)

    def state(x, y, offset=0):
        return reach(x, y) if horizon is None else reach(x, y, t + offset)

    clock = [] if horizon is None else [t >= 0, t < horizon]

    def rule(label, source, target, guards):
        fp.rule(state(*target, offset=1), [state(*source), *guards, *clock],
                name=f"{label}_{name}")

    fp.fact(reach(*start) if horizon is None else reach(*start, 0))
    rule("main0", (a+1, 3*q), (a, 8*q+6), [a >= 0, q >= 0])
    rule("main1", (a+2, 3*q+1), (a, 8*q+16), [a >= 0, q >= 0])
    rule("main2", (a+2, 3*q+2), (a, 8*q+22), [a >= 0, q >= 0])
    rule("reset0", (0, 3*q), (2*q, 8), [q >= 0])
    rule("zero1", (0, 3*q+1), (0, 8*q+5), [q >= 0])
    rule("zero2", (0, 3*q+2), (0, 8*q+5), [q >= 0])
    rule("reset1", (1, 3*q+2), (2*q+4, 8), [q >= 0])
    fp.rule(bad(), [state(1, 3*q+1), q >= 0, *clock], name="halt_" + name)
    return fp, reach, bad


def query(z3, output: Path, deadline: float, name: str,
          start: tuple[int, int], horizon: int | None, seconds: float) -> dict:
    remaining = deadline - time.monotonic() - 1
    record = {"case": name, "start": start, "horizon": horizon}
    if remaining <= 0:
        return {**record, "status": "unknown", "reason": "internal_budget_exhausted"}
    timeout_ms = max(1, int(1000 * min(seconds, remaining)))
    fp, reach, bad = build_fixedpoint(z3, name, start, horizon, timeout_ms)
    (output / f"{name}.smt2").write_text(fp.to_string([bad()]))
    began = time.monotonic()
    try:
        record["status"] = str(fp.query(bad()))
    except z3.Z3Exception as error:
        record.update(status="unknown", exception=str(error))
    record.update(seconds=time.monotonic() - began, timeout_ms=timeout_ms)
    if record["status"] == "unknown":
        try:
            record["reason"] = fp.reason_unknown()
        except z3.Z3Exception as error:
            record["reason_exception"] = str(error)
    if record["status"] in ("sat", "unsat"):
        try:
            answer = fp.get_answer().sexpr()
            (output / f"{name}.answer.smt2").write_text(answer + "\n")
            record["answer_bytes"] = len(answer.encode())
        except z3.Z3Exception as error:
            record["answer_exception"] = str(error)
    try:
        cover = fp.get_cover_delta(-1, reach).sexpr()
        (output / f"{name}.cover.smt2").write_text(cover + "\n")
        record["cover_bytes"] = len(cover.encode())
    except z3.Z3Exception as error:
        record["cover_exception"] = str(error)
    record["cover_status"] = "untrusted solver diagnostic; not an invariant certificate"
    (output / f"{name}.statistics.txt").write_text(str(fp.statistics()) + "\n")
    return record


def worker(args) -> None:
    import resource

    resource.setrlimit(resource.RLIMIT_AS, (2*1024**3, 2*1024**3))
    began = time.monotonic()
    deadline = began + args.internal_seconds
    summary = {
        "suite": args.suite, "address_limit_bytes": 2*1024**3,
        "internal_budget_seconds": args.internal_seconds,
        "whole_machine_status": "unresolved; this experiment supplies no proof",
        **check_ground_cases(args.output), "queries": [],
    }
    if args.suite != "ground":
        if args.solver_path:
            sys.path.insert(0, str(args.solver_path.resolve()))
        try:
            import z3
        except ImportError as error:
            raise SystemExit(f"Optional dependency missing: install z3-solver=={PINNED_Z3_VERSION}") from error
        summary["solver_version"] = z3.get_full_version()
        if summary["solver_version"] != PINNED_Z3_VERSION:
            raise SystemExit(f"Expected Z3 {PINNED_Z3_VERSION}; found {summary['solver_version']}")
        cases = FULL_CASES if args.suite == "full" else CONTROL_CASES
        for name, start, horizon, seconds, expected in cases:
            record = query(z3, args.output, deadline, name, start, horizon, seconds)
            record["expected"] = expected
            summary["queries"].append(record)
            print(json.dumps(record), flush=True)
            if record["status"] not in (expected, "unknown"):
                raise AssertionError(f"Fixture polarity mismatch: {record}")
        if args.suite == "full":
            record = query(z3, args.output, deadline, "blank_unbounded", (0, 0), None,
                           min(90, max(0, deadline-time.monotonic()-2)))
            summary["queries"].append(record)
            print(json.dumps(record), flush=True)
    summary["total_seconds"] = time.monotonic() - began
    (args.output / "results.json").write_text(json.dumps(summary, indent=2) + "\n")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", choices=("full", "controls", "ground"), default="controls")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--internal-seconds", type=float, default=110)
    parser.add_argument("--external-seconds", type=float, default=120)
    parser.add_argument("--solver-path", type=Path,
                        help="optional directory containing a pinned z3 package")
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if not 0 < args.internal_seconds < args.external_seconds <= 120:
        parser.error("require 0 < internal-seconds < external-seconds <= 120")
    if args.internal_seconds > 110:
        parser.error("internal-seconds must be at most 110")
    if sys.platform == "win32":
        parser.error("this bounded runner requires POSIX resource limits")
    if args.worker:
        worker(args)
        return
    if args.output.exists() and any(args.output.iterdir()):
        parser.error("output directory must be empty or new")
    args.output.mkdir(parents=True, exist_ok=True)
    command = [sys.executable, str(Path(__file__).resolve()), *sys.argv[1:], "--worker"]
    began = time.monotonic()
    timed_out = False
    with (args.output / "stdout.log").open("w") as stdout, \
            (args.output / "stderr.log").open("w") as stderr:
        process = subprocess.Popen(command, stdout=stdout, stderr=stderr)
        try:
            process.wait(timeout=args.external_seconds)
        except subprocess.TimeoutExpired:
            timed_out = True
            process.kill()
            process.wait()
    stderr_text = (args.output / "stderr.log").read_text()
    result = {
        "exit_code": process.returncode, "external_timeout": timed_out,
        "elapsed_seconds": time.monotonic()-began,
        "external_budget_seconds": args.external_seconds,
        "solver_assertion_diagnostic": "ASSERTION VIOLATION" in stderr_text,
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "whole_machine_status": "unresolved; no solver result is certified by this runner",
    }
    (args.output / "exit.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
    if process.returncode != 0 or timed_out:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
