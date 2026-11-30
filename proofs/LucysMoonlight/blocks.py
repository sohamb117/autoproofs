#!/usr/bin/env python3
"""Exact, bounded block exploration of Lucy's Moonlight's main phase.

Write the even second counter as b = 2*n. While the first counter can
pay the next decrement, the published macro map becomes

    F(3*q)   = 8*q + 3,   decrement 1
    F(3*q+1) = 8*q + 11,  decrement 2
    F(3*q+2) = 8*q + 12,  decrement 2.

This is the *unrestricted main map*. It does not include resets or the
zero phase. A target cost queries where a supplied first counter reaches
the end of this phase; it does not assert that the supplied state is
reachable from the blank tape. Exhausting either budget is unresolved.

For k steps, n = 3**k*q + r gives

    F**k(n) = 8**k*q + F**k(r).

The next k residues, hence their cumulative decrement, depend only on r.
An induction proves this: equal residues select the same affine branch,
and the difference is multiplied by 8/3 at each step. The implementation
below builds these finite tables recursively and uses a shift for 8**k.
This evaluator is regression-tested, not a Lean-certified evaluator.

Examples, from the repository root:

    python proofs/LucysMoonlight/blocks.py --steps 100000
    python proofs/LucysMoonlight/blocks.py --target-cost 11292 --steps 10000

No practical block size makes the known ~10**2902-cost phase traversable.
"""

from __future__ import annotations

import argparse
from array import array
from dataclasses import dataclass
import hashlib
import json
import sys


def main_step(n: int) -> tuple[int, int]:
    """Return (F(n), decrement); all nonnegative n are allowed."""
    if n < 0:
        raise ValueError("the main counter must be nonnegative")
    q, r = divmod(n, 3)
    return 8 * q + (3, 11, 12)[r], 1 if r == 0 else 2


class BlockTable:
    """Finite exact main-orbit table; the size cap bounds table memory.

    At size 14 the final tables have 3**14 entries, about 43 MB of raw
    array storage on platforms with an eight-byte unsigned long long.
    Temporary preceding tables add approximately another third.
    """

    def __init__(self, size: int = 12):
        if not 1 <= size <= 14:
            raise ValueError("block size must be between 1 and 14")
        values, costs = array("Q", [0]), array("B", [0])
        modulus, multiplier = 1, 1
        for _ in range(size):
            following_values, following_costs = array("Q"), array("B")
            for residue in range(3 * modulus):
                following, cost = main_step(residue)
                quotient, low = divmod(following, modulus)
                following_values.append(multiplier * quotient + values[low])
                following_costs.append(cost + costs[low])
            values, costs = following_values, following_costs
            modulus *= 3
            multiplier *= 8
        self.size = size
        self.modulus = modulus
        self.values = values
        self.costs = costs

    def advance(self, n: int) -> tuple[int, int]:
        """Return exactly (F**size(n), cumulative decrement)."""
        if n < 0:
            raise ValueError("the main counter must be nonnegative")
        quotient, residue = divmod(n, self.modulus)
        return (quotient << (3 * self.size)) + self.values[residue], self.costs[residue]


@dataclass(frozen=True)
class MainRun:
    n: int
    steps: int
    cost: int
    stop: str
    remaining: int | None
    boundary_action: str | None


def explore_main(*, start_n: int = 4, max_steps: int = 100000,
                 max_bits: int = 200000, target_cost: int | None = None,
                 table: BlockTable | None = None) -> MainRun:
    """Explore within both budgets, optionally stopping at a phase boundary.

    ``target_cost`` is the supplied phase's initial first counter a.
    A boundary is reported before applying the reset, zero-phase or
    halting transition. ``steps`` counts only main transitions performed.
    ``n`` and ``remaining`` therefore reconstruct the boundary as
    (a, b) = (remaining, 2*n). Limits retain the last permitted state.
    """
    if start_n < 0 or max_steps < 0 or max_bits < 1:
        raise ValueError("require nonnegative counter/steps and positive max_bits")
    if target_cost is not None and target_cost < 0:
        raise ValueError("target cost must be nonnegative")
    if start_n.bit_length() > max_bits:
        raise ValueError("starting main counter exceeds max_bits")
    table = table if table is not None else BlockTable()
    n, steps, cost = start_n, 0, 0
    while True:
        remaining = None if target_cost is None else target_cost - cost
        if remaining == 0:
            return MainRun(n, steps, cost, "main_phase_boundary", 0, "zero_counter")
        if remaining == 1:
            residue = n % 3
            if residue != 0:
                action = "reset" if residue == 1 else "halt"
                return MainRun(n, steps, cost, "main_phase_boundary", 1, action)
        if steps == max_steps:
            return MainRun(n, steps, cost, "step_limit", remaining, None)

        length = 0
        if max_steps - steps >= table.size:
            block_n, block_cost = table.advance(n)
            if ((remaining is None or block_cost <= remaining)
                    and block_n.bit_length() <= max_bits):
                following, decrement, length = block_n, block_cost, table.size
        if length == 0:
            following, decrement = main_step(n)
            length = 1
        # A block whose endpoint exceeds the guard falls back to one step.
        # F(n) > n, so this identifies the exact first excluded main state.
        if following.bit_length() > max_bits:
            return MainRun(n, steps, cost, "bit_limit", remaining, None)
        n, steps, cost = following, steps + length, cost + decrement


def brief(n: int) -> dict:
    """Compact identity of an integer; the digest is not proof evidence."""
    decimal = str(n)
    return {"bits": n.bit_length(), "digits": len(decimal),
            "prefix": decimal[:32], "suffix": decimal[-32:],
            "decimal_sha256": hashlib.sha256(decimal.encode("ascii")).hexdigest()}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start-n", type=int, default=4,
                        help="initial half-second-counter n=b/2 (default: 4)")
    parser.add_argument("--target-cost", type=int,
                        help="supplied first counter a; stop at its main-phase boundary")
    parser.add_argument("--steps", type=int, default=100000,
                        help="maximum main transitions (default: 100000)")
    parser.add_argument("--max-bits", type=int, default=200000,
                        help="maximum bits in n (default: 200000)")
    parser.add_argument("--block-size", type=int, default=12, choices=range(1, 15))
    args = parser.parse_args()
    try:
        table = BlockTable(args.block_size)
        run = explore_main(start_n=args.start_n, max_steps=args.steps,
                           max_bits=args.max_bits, target_cost=args.target_cost,
                           table=table)
    except ValueError as error:
        parser.error(str(error))
    if hasattr(sys, "set_int_max_str_digits"):
        largest_bits = max(args.max_bits, run.cost.bit_length(),
                           (args.target_cost or 0).bit_length())
        sys.set_int_max_str_digits(max(4300, largest_bits + 100))
    print(json.dumps({
        "model": "unrestricted Lucy's Moonlight main phase, n=b/2",
        "stop": run.stop,
        "whole_machine_status": "unresolved",
        "note": "A supplied phase boundary is not a proof of blank-tape reachability. "
                "Step and bit limits do not decide halting.",
        "main_steps": run.steps,
        "block_size": table.size,
        "n": brief(run.n),
        "cost_consumed": brief(run.cost),
        "first_counter_remaining": None if run.remaining is None else brief(run.remaining),
        "boundary_action": run.boundary_action,
    }, indent=2))


if __name__ == "__main__":
    main()
