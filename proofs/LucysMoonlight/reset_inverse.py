#!/usr/bin/env python3
"""Exact inverse of the partial first-return map C(a,8) -> C(A,8).

The parent domain is all nonnegative integers. An immediate reset includes
both the a=1 reset and the a=0 boundary reset with no zero-loop updates.
A zero reset includes at least one zero-loop update. This module finds past
checkpoint edges; it never decides what a supplied checkpoint will do next.

Examples, from the repository root:
    python proofs/LucysMoonlight/reset_inverse.py 4232
    python proofs/LucysMoonlight/reset_inverse.py 11292 --ancestry
    python proofs/LucysMoonlight/reset_inverse.py --checkpoint-file proofs/LucysMoonlight/checkpoints.json --ancestry

The algebraic inverse is implemented and tested here, not certified in Lean.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import sys


@dataclass(frozen=True)
class ResetParent:
    parent: int
    kind: str
    main_steps: int
    zero_steps: int


@dataclass(frozen=True)
class InverseResult:
    output: int
    parents: tuple[ResetParent, ...]
    complete: bool
    work_units: int


@dataclass(frozen=True)
class AncestryResult:
    output: int
    nodes: tuple[InverseResult, ...]
    complete: bool
    reaches_initial_checkpoint: bool | None
    work_units: int


class _Exhausted(Exception):
    pass


class _Budget:
    def __init__(self, limit: int):
        if not isinstance(limit, int) or limit < 0:
            raise ValueError("max_work must be a nonnegative integer")
        self.limit, self.used = limit, 0

    def tick(self):
        if self.used == self.limit:
            raise _Exhausted
        self.used += 1


def _inverse_balanced(y: int) -> int | None:
    """Inverse on the image x mod 8 in {0,7} of the balanced main map.

    With x=n+4, R(3q)=8q, R(3q+1)=8q-1, R(3q+2)=8q+7.
    The universal orbit starts at x=8. On the stated image, at most one
    predecessor is possible; every returned predecessor is smaller.
    """
    if y % 8 == 0:
        x = 3 * (y // 8)
    elif y % 8 == 7:
        q = (y + 1) // 8
        if q % 8 in (2, 5):
            x = 3 * q + 1
        elif q % 8 in (0, 3):
            x = 3 * q - 1
        else:
            return None
    else:
        return None
    if x < 0 or x % 8 not in (0, 7) or x >= y:
        return None
    return x


def _orbit_rank(x: int, budget: _Budget) -> tuple[int, int] | None:
    """Return (main-orbit index, total decrement) if x=F^j(4)+4."""
    index = weight = 0
    while x > 8:
        budget.tick()
        predecessor = _inverse_balanced(x)
        if predecessor is None:
            return None
        index += 1
        weight += 1 if predecessor % 3 == 1 else 2
        x = predecessor
    return (index, weight) if x == 8 else None


def _inverse_zero(y: int) -> int | None:
    """Invert floor(8*z/3) with z mod 3 != 0 (no earlier zero exit)."""
    if y % 8 == 2:
        return (3 * y + 2) // 8
    if y % 8 == 5:
        return (3 * y + 1) // 8
    return None


def _parents(output: int, budget: _Budget) -> InverseResult:
    before = budget.used
    found: list[ResetParent] = []
    try:
        if output % 4 == 0:
            # Both immediate branches have 2*A+7 at the next balanced
            # orbit point. Its weight is one greater than the parent a.
            rank = _orbit_rank(2 * output + 7, budget)
            if rank is not None and rank[0] > 0:
                found.append(ResetParent(rank[1] - 1, "immediate_reset", rank[0] - 1, 0))
        elif output % 16 == 14:
            # Write the zero-loop state b=8*y-3. It evolves by
            # y -> floor(8*y/3), and exits exactly at y=3*m, A=16*m-2.
            y, depth = 3 * ((output + 2) // 16), 1
            while y is not None and y > 0:
                budget.tick()
                n = (3 * y - 1) // 2
                rank = _orbit_rank(n + 4, budget)
                if rank is not None:
                    found.append(ResetParent(rank[1], "zero_reset", rank[0], depth))
                y = _inverse_zero(y)
                depth += 1
    except _Exhausted:
        return InverseResult(output, tuple(found), False, budget.used - before)
    # A reset strictly increases its initial counter, even when the zero
    # loop overshoots. This also prevents ancestry cycles.
    assert all(0 <= item.parent < output for item in found)
    return InverseResult(output, tuple(found), True, budget.used - before)


def reset_predecessors(output: int, *, max_work: int = 100000,
                       even_only: bool = False) -> InverseResult:
    """Find every completed first-return parent, within a work budget.

    A work unit is one inverse balanced step or one zero-chain candidate.
    If complete=False, returned parents are found candidates; absence of
    other parents has not been established. No forward simulation is used.
    The optional even filter is appropriate for post-reset blank orbits.
    """
    if not isinstance(output, int) or output < 0:
        raise ValueError("output must be a nonnegative integer")
    result = _parents(output, _Budget(max_work))
    if even_only:
        result = InverseResult(output, tuple(p for p in result.parents if p.parent % 2 == 0),
                               result.complete, result.work_units)
    return result


def trace_ancestry(output: int, *, max_work: int = 100000,
                   even_only: bool = True) -> AncestryResult:
    """Trace smaller reset parents, treating C(0,8) as the initial checkpoint.

    All reset outputs are even. The default filter therefore excludes odd
    parents from possible blank-orbit ancestry. Multiple parents are kept;
    uniqueness is not assumed. Reaching zero establishes a past macro-map
    checkpoint chain only, not a future halting decision.
    """
    if not isinstance(output, int) or output < 0:
        raise ValueError("output must be a nonnegative integer")
    budget, pending, seen, nodes = _Budget(max_work), [output], set(), []
    complete, found_initial = True, False
    while pending:
        value = pending.pop()
        if value in seen:
            continue
        seen.add(value)
        if value == 0:
            found_initial = True
            nodes.append(InverseResult(0, (), True, 0))
            continue
        result = _parents(value, budget)
        if even_only:
            result = InverseResult(value, tuple(p for p in result.parents if p.parent % 2 == 0),
                                   result.complete, result.work_units)
        nodes.append(result)
        pending.extend(parent.parent for parent in result.parents)
        if not result.complete:
            complete = False
            break
    reaches = True if found_initial else False if complete else None
    return AncestryResult(output, tuple(nodes), complete, reaches, budget.used)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?", help="nonnegative checkpoint counter A")
    parser.add_argument("--checkpoint-file", type=Path,
                        help="read A from a JSON final_state [A,8]; does not trust its claimed status")
    parser.add_argument("--ancestry", action="store_true",
                        help="trace even parents back toward initial C(0,8)")
    parser.add_argument("--even-only", action="store_true",
                        help="filter immediate predecessors to even parents")
    parser.add_argument("--max-work", type=int, default=100000)
    parser.add_argument("--max-digits", type=int, default=5000,
                        help="input/output serialization guard (default covers the known checkpoint)")
    args = parser.parse_args()
    if (args.output is None) == (args.checkpoint_file is None):
        parser.error("provide exactly one output counter or --checkpoint-file")
    if not 1 <= args.max_digits <= 100000:
        parser.error("--max-digits must be between 1 and 100000")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(max(4300, args.max_digits + 10))
    try:
        raw = args.output
        if args.checkpoint_file is not None:
            state = json.loads(args.checkpoint_file.read_text())["final_state"]
            if not isinstance(state, list) or len(state) != 2 or str(state[1]) != "8":
                raise ValueError("checkpoint file must contain final_state [A,8]")
            raw = str(state[0])
        if not raw.isascii() or not raw.isdecimal() or len(raw) > args.max_digits:
            raise ValueError("output must be nonnegative decimal digits within --max-digits")
        value = int(raw)
        if args.ancestry:
            result = trace_ancestry(value, max_work=args.max_work)
        else:
            result = reset_predecessors(value, max_work=args.max_work, even_only=args.even_only)
    except (ValueError, KeyError, TypeError, OSError) as error:
        parser.error(str(error))
    print(json.dumps({"model": "partial checkpoint first-return map C(a,8) -> C(A,8)",
                      "parent_domain": "even nonnegative integers" if args.ancestry or args.even_only else "all nonnegative integers",
                      "whole_machine_status": "unresolved",
                      "note": "Past checkpoint ancestry only; no decision about future halting. Native inverse arithmetic is not Lean-certified.",
                      "result": asdict(result)}, indent=2))


if __name__ == "__main__":
    main()
