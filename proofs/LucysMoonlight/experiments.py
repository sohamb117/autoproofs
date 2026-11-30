#!/usr/bin/env python3
"""Finite structural searches for Lucy's Moonlight; none decides halting.

Reproduce the committed results from the repository root:
    python proofs/LucysMoonlight/experiments.py --write proofs/LucysMoonlight/experiments.json

Searches concern the universal main orbit n_0=4, where n=b/2 and
F(3q)=8q+3, F(3q+1)=8q+11, F(3q+2)=8q+12. A fixed-point substitution
search directly on observed symbols excludes only the tested image lengths
and alphabet. Finite factor/kernel counts do not establish nonautomaticity.
"""

from __future__ import annotations

import argparse
from bisect import bisect_right
from collections import Counter
from itertools import product
import json
from pathlib import Path


def main_update(n: int) -> int:
    q, r = divmod(n, 3)
    return 8 * q + (3, 11, 12)[r]


def universal_residues(terms: int) -> list[int]:
    n, result = 4, []
    for _ in range(terms):
        q, r = divmod(n, 3)
        result.append(r)
        n = 8 * q + (3, 11, 12)[r]
    return result


def substitution_search(word: str, max_image_length: int) -> dict:
    """Test w=h(w) with fixed observed alphabet and bounded nonempty images.

    The initial symbol's image must have length >=2, so h is prolongable
    there. For fixed image lengths, first occurrences uniquely determine
    every image. Identity maps and hidden-alphabet codings are outside scope.
    """
    alphabet = sorted(set(word))
    tested, surviving = 0, []
    for lengths in product(range(1, max_image_length + 1), repeat=len(alphabet)):
        sizes = dict(zip(alphabet, lengths))
        if sizes[word[0]] < 2:
            continue
        tested += 1
        images, offset, rejected = {}, 0, False
        for symbol in word:
            end = offset + sizes[symbol]
            if end > len(word):
                break
            block = word[offset:end]
            if symbol in images and images[symbol] != block:
                rejected = True
                break
            images[symbol] = block
            offset = end
        if not rejected:
            surviving.append({"lengths": sizes, "images": images})
    return {
        "scope": "prolongable fixed points directly on the observed alphabet; no hidden coding",
        "prefix_length": len(word),
        "alphabet": alphabet,
        "max_image_length": max_image_length,
        "initial_image_min_length": 2,
        "length_vectors_tested": tested,
        "surviving_candidates": surviving,
    }


def word_statistics(word: str) -> dict:
    complexities = {
        str(k): len({word[i:i+k] for i in range(len(word)-k+1)})
        for k in (1, 2, 3, 4, 6, 8, 10, 12, 16, 24)
    }
    kernels = {}
    for base in (2, 3, 4, 8):
        levels = []
        for depth in range(1, 5):
            stride = base ** depth
            if stride * 32 > len(word):
                break
            samples = {word[r:r + stride * 32:stride] for r in range(stride)}
            levels.append({"depth": depth, "subsequences": stride,
                           "sample_length": 32, "distinct_samples": len(samples)})
        kernels[str(base)] = levels
    return {"factor_complexity": complexities, "sampled_kernels": kernels}


def checkpoint_phases(max_a: int, zero_budget: int = 1000) -> dict[int, dict]:
    """Exact first phase from every C(a,8), for 0 <= a <= max_a.

    Main phases share one universal orbit. At cumulative decrement w, a=w
    reaches zero; a=w+1 halts iff the current n has residue 2. Other boundary
    cases reset. Zero phases are separately bounded; a cap is unresolved.
    """
    result, n, w, j = {}, 4, 0, 0
    while w <= max_a:
        q, r = divmod(n, 3)
        b, zero_steps = 2 * n, 0
        while b % 3 and zero_steps < zero_budget:
            b = 8 * (b // 3) + 5
            zero_steps += 1
        if b % 3:
            kind, successor = "zero_budget", None
        else:
            kind = "zero_reset" if zero_steps else "boundary_reset"
            successor = 2 * (b // 3)
        result[w] = {"outcome": kind, "successor": successor,
                     "main_steps": j, "zero_steps": zero_steps}
        if r and w + 1 <= max_a:
            result[w + 1] = {
                "outcome": "halt" if r == 2 else "direct_reset",
                "successor": None if r == 2 else 4 * q + 4,
                "main_steps": j, "zero_steps": 0,
            }
        w += 1 if r == 0 else 2
        n = 8 * q + (3, 11, 12)[r]
        j += 1
    assert len(result) == max_a + 1
    return result


def first_phase_lookup(residues: list[int]):
    weights, w = [], 0
    for r in residues:
        weights.append(w)
        w += 1 if r == 0 else 2

    def lookup(a: int) -> dict:
        if not 0 <= a < w:
            return {"outcome": "outside_prefix"}
        j = bisect_right(weights, a) - 1
        left, r = a - weights[j], residues[j]
        outcome = "zero_or_boundary" if left == 0 else "halt" if r == 2 else "direct_reset"
        return {"outcome": outcome, "main_steps": j, "remaining_a": left,
                "n_mod_3": r}
    return lookup, w


def run_experiments() -> dict:
    residues = universal_residues(30000)
    residue_word = "".join(map(str, residues))
    weight_word = "".join("1" if r == 0 else "2" for r in residues)
    phases = checkpoint_phases(10000)
    even = {a: record for a, record in phases.items() if a % 2 == 0}
    first_phase, covered_a = first_phase_lookup(residues)

    # Every residue represented among even a has both an immediate main-phase
    # halt and a completed reset, for these specific small moduli and inputs.
    mixed_classes = []
    for modulus in range(1, 129):
        classes = {}
        for a, record in even.items():
            label = "halt" if record["outcome"] == "halt" else "reset"
            if record["outcome"] == "zero_budget":
                label = "unresolved"
            classes.setdefault(a % modulus, {}).setdefault(label, a)
        mixed = {r: outcomes for r, outcomes in classes.items()
                 if "halt" in outcomes and "reset" in outcomes}
        mixed_classes.append({
            "modulus": modulus,
            "attainable_classes": len(classes),
            "classes_with_both_outcomes": len(mixed),
            "largest_witness_needed": max(max(v["halt"], v["reset"]) for v in mixed.values()),
        })

    # Constrained examples use actual outputs of checkpoint phases, rather
    # than merely an arbitrary value in the same congruence class.
    short_reset_chains = []
    for a in range(25):
        record = phases[a]
        successor = record["successor"]
        if successor is not None and successor < covered_a:
            short_reset_chains.append({"start_a": a, "reset_kind": record["outcome"],
                                       "successor_a": successor,
                                       "successor_phase": first_phase(successor)})
    first_14_mod_16_halt = next(a for a in range(14, 10001, 16)
                                if phases[a]["outcome"] == "halt")
    return {
        "status": "unresolved",
        "scope": "finite experiments in the published macro map; no halting decision or new TM correspondence proof",
        "universal_main_orbit": {"initial_n": 4, "residue_terms": len(residues),
                                 "residue_prefix": residue_word[:120],
                                 "checkpoint_indices_covered_exclusive": covered_a},
        "residue_word": {**word_statistics(residue_word),
                         "substitution_search": substitution_search(residue_word[:10000], 16)},
        "weight_word": {**word_statistics(weight_word),
                        "substitution_search": substitution_search(weight_word[:10000], 32)},
        "even_checkpoint_phases": {
            "a_min": 0, "a_max": 10000, "a_step": 2,
            "zero_phase_budget": 1000,
            "outcomes": dict(sorted(Counter(r["outcome"] for r in even.values()).items())),
            "largest_completed_zero_phase": max(r["zero_steps"] for r in even.values()),
            "modulus_checks": mixed_classes,
        },
        "reset_constraints": {
            "least_a_14_mod_16_halting_in_first_phase": first_14_mod_16_halt,
            "arbitrary_zero_phase_counterexample": {
                "macro_prefix": [[0, 16], [0, 45], [30, 8]],
                "then_first_phase": first_phase(30),
                "limitation": "C(0,16) is an arbitrary state, not asserted reachable from the blank tape or C(a,8)",
            },
            "checkpoint_reset_chains": short_reset_chains,
            "limitation": "zero-reset successors tested here do not establish a universal closure theorem; reset is not nonhalting",
        },
        "interpretation": [
            "The tested substitutions fail; larger alphabets, longer images, and other codings remain possible.",
            "Factor counts and sampled kernels are finite evidence, not a nonautomaticity proof.",
            "No residue class modulo m<=128 classifies first-phase halt versus reset for all even checkpoint inputs.",
            "The constrained reset 12 -> 4232 -> HALT refutes the claim that every reset successor avoids a next-phase halt.",
            "These experiments do not classify the specific 2902-digit checkpoint reached from the blank tape.",
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--write", type=Path)
    output.add_argument("--verify", type=Path)
    args = parser.parse_args()
    evidence = run_experiments()
    result = json.dumps(evidence, indent=2, sort_keys=True) + "\n"
    if args.verify:
        if json.loads(args.verify.read_text()) != evidence:
            parser.error("experiment artifact differs from the recomputed results")
        print("Finite experiment artifact verified; halting remains unresolved.")
    elif args.write:
        args.write.write_text(result)
        print(f"Wrote {args.write}; finite experiments leave halting unresolved.")
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
