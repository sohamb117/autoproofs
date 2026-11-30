#!/usr/bin/env python3
"""Bounded exact exploration of Lucy's Moonlight's published two-counter map.

The map is Ligocki's C(a, b) acceleration, not one raw Turing-machine step.
A budget or size limit is an unresolved result, never a nonhalting certificate.
Source: https://www.sligocki.com/2025/04/21/lucys-moonlight.html

Examples (from the repository root):
    python proofs/LucysMoonlight/search.py
    python proofs/LucysMoonlight/search.py --verify proofs/LucysMoonlight/checkpoints.json
    python proofs/LucysMoonlight/search.py --steps 7000
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import sys

State = tuple[int, int]


def step(state: State) -> State | None:
    """One published macro transition; None is the explicit halting branch."""
    a, b = state
    if a < 0 or b < 0:
        raise ValueError("counters must be nonnegative")
    q, r = divmod(b, 3)
    if a == 0:
        return (2 * q, 8) if r == 0 else (0, 8 * q + 5)
    if r == 0:
        return a - 1, 8 * q + 6
    if a == 1:
        return None if r == 1 else (2 * q + 4, 8)
    return a - 2, 8 * q + (16 if r == 1 else 22)


def main_run(state: State, max_steps: int) -> tuple[int, State]:
    """Batch one run of a single main-phase residue, with an exact formula.

    For residue r, set c = (18, 40, 50)[r] and u = 5*b + c. The
    corresponding branch is b' = (8*b+c)/3, hence u' = 8*u/3. Its
    consecutive run length is v_3(u); stop earlier at the a-boundary or
    the requested budget. This acceleration does not skip arbitrary
    Collatz residue sequences and cannot decide the enormous next phase.
    The formula is justified algebraically and regression-tested here, not
    certified by Lean. In Python it reduces map evaluations but can be slower
    than ordinary stepping, so batching is disabled by default.
    """
    a, b = state
    if min(a, b, max_steps) < 0:
        raise ValueError("counters and budget must be nonnegative")
    r = b % 3
    decrement = 1 if r == 0 else 2
    limit = min(max_steps, a // decrement)
    c = (18, 40, 50)[r]
    quotient = 5 * b + c
    length = 0
    while length < limit and quotient % 3 == 0:
        quotient //= 3
        length += 1
    if length == 0:
        return 0, state
    numerator = 8 ** length * quotient - c
    # Divisibility by five follows from 8 == 3 (mod 5); retain a runtime
    # check to catch implementation mistakes in the acceleration.
    assert numerator % 5 == 0
    return length, (a - decrement * length, numerator // 5)


@dataclass
class Run:
    state: State | None
    steps: int
    stop: str
    checkpoints: list[tuple[int, int]]


def explore(start: State = (0, 0), *, max_steps: int = 6822,
            max_bits: int = 12000, accelerate: bool = False) -> Run:
    """Run at most max_steps macro transitions, with an integer-size guard.

    A bit-limit result retains the last state within the limit. Checkpoint
    indices count transitions from start; the blank tape reaches C(0, 0)
    after two raw TM steps, which are not included here.
    """
    if max_steps < 0 or max_bits < 1 or min(start) < 0:
        raise ValueError("require nonnegative counters/steps and positive max_bits")
    if max(start).bit_length() > max_bits:
        raise ValueError("starting state exceeds max_bits")
    state = start
    checkpoints = [(0, state[0])] if state[1] == 8 else []
    n = 0
    while n < max_steps:
        length, following = main_run(state, max_steps - n) if accelerate else (0, state)
        # Main-phase b strictly increases. If the batched endpoint is too
        # large, fall back to one step to find the exact size-limit boundary.
        if length == 0 or max(following).bit_length() > max_bits:
            length, following = 1, step(state)
        if following is None:
            return Run(None, n + 1, "halted", checkpoints)
        if max(following).bit_length() > max_bits:
            return Run(state, n, "bit_limit", checkpoints)
        state = following
        n += length
        if state[1] == 8:
            checkpoints.append((n, state[0]))
    return Run(state, max_steps, "step_limit", checkpoints)


def decimal_sha256(n: int) -> str:
    """Hash ASCII decimal digits, with no whitespace or trailing newline."""
    return hashlib.sha256(str(n).encode("ascii")).hexdigest()


def certificate() -> dict:
    """Exact canonical orbit prefix, explicitly not a halting proof."""
    run = explore()
    return {
        "machine": "1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA",
        "model": "Ligocki C(a,b) two-counter macro map",
        "start": [0, 0],
        "status": "unresolved",
        "macro_steps": run.steps,
        "stop": run.stop,
        "final_state": None if run.state is None else [str(x) for x in run.state],
        "checkpoints": [
            {"macro_step": n, "a": str(a), "b": 8,
             "a_decimal_sha256": decimal_sha256(a)}
            for n, a in run.checkpoints
        ],
    }


def verify_certificate(path: Path) -> None:
    """Recompute the canonical 6,822-step prefix and compare every field."""
    expected = certificate()
    supplied = json.loads(path.read_text())
    if supplied != expected:
        raise ValueError("certificate differs from the recomputed exact orbit")


def summarize(run: Run) -> dict:
    def brief(n: int) -> dict:
        digits = str(n)
        return {"digits": len(digits), "prefix": digits[:32],
                "suffix": digits[-32:], "decimal_sha256": decimal_sha256(n)}

    result = {
        "stop": run.stop,
        "status": "halted in the macro model" if run.state is None else "unresolved",
        "macro_steps": run.steps,
        "checkpoints": [{"macro_step": n, "a": brief(a)}
                        for n, a in run.checkpoints],
    }
    if run.state is not None:
        a, b = run.state
        result["final_state"] = {"a": brief(a), "b": brief(b)}
        # Until a <= 1, each main-phase transition decreases a by at most 2.
        result["main_steps_needed_to_reach_a_at_most_one"] = brief(a // 2)
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--steps", type=int, default=6822)
    parser.add_argument("--max-bits", type=int, default=12000)
    parser.add_argument("--accelerate", action="store_true",
                        help="batch consecutive identical main-phase residues exactly")
    parser.add_argument("--verify", type=Path, metavar="CERTIFICATE")
    parser.add_argument("--write-certificate", type=Path, metavar="PATH",
                        help="write the canonical 6,822-step certificate")
    args = parser.parse_args()
    # The integer guard bounds both computation and decimal serialization.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(max(4300, args.max_bits + 100))
    if args.verify is not None:
        verify_certificate(args.verify)
        print("Exact 6,822-step macro prefix verified; halting remains unresolved.")
        return
    if args.write_certificate is not None:
        args.write_certificate.write_text(json.dumps(certificate(), indent=2) + "\n")
        print(f"Wrote {args.write_certificate}; halting remains unresolved.")
        return
    print(json.dumps(summarize(explore(max_steps=args.steps, max_bits=args.max_bits,
                                       accelerate=args.accelerate)), indent=2))


if __name__ == "__main__":
    main()
