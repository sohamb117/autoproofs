#!/usr/bin/env python3
"""Exact negative checkpoint corpus for a main-phase halting certificate.

For the shared half-counter orbit n_0=4 and accumulated cost w_0=0, fuel w_j
reaches a zero boundary. Fuel w_j+1 reaches a reset boundary when n_j%3=1.
Both families must be excluded by a main-phase certificate. Other fuels are
left unlabeled: this module never creates positive samples or claims global
nonhalting. MainPhaseNegatives.lean proves the generic exclusion statements.

The bounded table is computed natively and cross-checked at every edge with
the independent full search.step recurrence. Its digest is provenance, not a
Lean certificate of the numerical table. No solver is imported or called.

Examples from the repository root:
  python proofs/LucysMoonlight/main_phase_negatives.py --limit 10000 --output /tmp/main-phase-negatives.json
  python proofs/LucysMoonlight/main_phase_negatives.py --verify proofs/LucysMoonlight/main_phase_negative_samples.json

The reproducible binary prefix is not required in the repository. Use
--write-prefix /tmp/main-prefix.bin when its bytes are wanted for inspection.
"""

from __future__ import annotations

import argparse
from collections import Counter
from contextlib import nullcontext
import hashlib
import json
from pathlib import Path
import struct
import time

from search import step

HEADER = b"lucys-moonlight-main-prefix-v1\n"
FIELDS = struct.Struct(">QQI")
PUMPING_FUELS = tuple(3906 + 6561*q for q in range(27))


def sample_digest(rows: list[dict]) -> str:
    encoded = json.dumps(rows, sort_keys=True, separators=(",", ":")).encode("ascii")
    return hashlib.sha256(encoded).hexdigest()


def build_corpus(limit: int, prefix_path: Path | None = None) -> dict:
    """Construct and independently replay the whole bounded shared prefix."""
    if type(limit) is not int or not 0 <= limit <= 10000:
        raise ValueError("require an integer fuel limit in 0..10000")
    digest = hashlib.sha256()
    byte_count = 0
    rows = []
    index, weight, n = 0, 0, 4
    funding = limit + 2
    context = prefix_path.open("xb") if prefix_path else nullcontext(None)
    with context as output:
        digest.update(HEADER)
        byte_count += len(HEADER)
        if output:
            output.write(HEADER)
        while True:
            if n.bit_length() > 20000:
                raise RuntimeError("prefix bit budget exceeded; corpus is unresolved")
            number = n.to_bytes(max(1, (n.bit_length() + 7) // 8), "big")
            record = FIELDS.pack(index, weight, len(number)) + number
            digest.update(record)
            byte_count += len(record)
            if output:
                output.write(record)
            if weight > limit:
                break
            rows.append({"fuel": weight, "main_updates": index, "boundary": "zero"})
            q, residue = divmod(n, 3)
            if residue == 1 and weight + 1 <= limit:
                rows.append({"fuel": weight + 1, "main_updates": index, "boundary": "reset"})
            following = 8*q + (3, 11, 12)[residue]
            cost = 1 if residue == 0 else 2
            # This independently verifies both the half-counter update and cost.
            if step((funding-weight, 2*n)) != (funding-weight-cost, 2*following):
                raise AssertionError("shared prefix disagrees with the full macro map")
            n, weight, index = following, weight + cost, index + 1
            if index > limit + 1:
                raise AssertionError("positive costs must cross the bounded fuel cap")
    fuels = [row["fuel"] for row in rows]
    if fuels != sorted(set(fuels)):
        raise AssertionError("negative samples must be unique and ordered")
    return {
        "schema_version": 1,
        "status": "complete_bounded_negative_samples",
        "scope": "Necessary rejections for a main-phase certificate, not global nonhalting claims.",
        "inclusive_fuel_range": [0, limit],
        "checkpoint_second_counter": 8,
        "negative_samples": rows,
        "negative_samples_sha256": sample_digest(rows),
        "negative_count": len(rows),
        "counts": dict(Counter(row["boundary"] for row in rows)),
        "unlabeled_count": limit + 1 - len(rows),
        "positive_samples_generated": 0,
        "prefix": {
            "sha256": digest.hexdigest(), "bytes": byte_count,
            "records": index + 1, "main_updates": index,
            "first_weight_above_limit": weight, "final_n_bits": n.bit_length(),
            "header_hex": HEADER.hex(),
            "format": "Header, then unsigned big-endian index(u64), cost(u64), n byte length(u32), and minimal unsigned big-endian n bytes; includes the first record beyond the fuel cap.",
        },
        "full_prefix_crosscheck": {
            "method": "Independent search.step replay with initial fuel limit+2",
            "funding_counter": funding, "main_updates_checked": index,
            "status": "passed",
        },
    }


def build_pumping_family() -> dict:
    """Verify the 27 targeted prefix completions without a residue cache.

    Every shared-prefix edge is independently replayed with search.step.
    Only the 27 requested fuels are returned; no other labels are inferred.
    """
    n, weight, index = 4, 0, 0
    funding = PUMPING_FUELS[-1] + 2
    rows = []
    residues = hashlib.sha256()
    while len(rows) < len(PUMPING_FUELS):
        if index > funding or n.bit_length() > 300000:
            raise RuntimeError("targeted prefix budget exceeded; labels unresolved")
        q, residue = divmod(n, 3)
        residues.update(bytes((residue,)))
        fuel = PUMPING_FUELS[len(rows)]
        if fuel == weight or (fuel == weight+1 and residue != 0):
            remaining = fuel-weight
            if remaining == 1 and residue != 1:
                raise ValueError("targeted fuel reaches halt and cannot be labeled negative")
            rows.append({"q": len(rows), "fuel": fuel, "main_steps": index,
                         "cost": weight, "remaining": remaining, "n_mod3": residue,
                         "outcome": "zero_boundary" if remaining == 0 else "immediate_reset"})
        if weight > fuel:
            raise AssertionError("targeted fuel was skipped without classification")
        following = 8*q + (3, 11, 12)[residue]
        cost = 1 if residue == 0 else 2
        if step((funding-weight, 2*n)) != (funding-weight-cost, 2*following):
            raise AssertionError("targeted prefix disagrees with the full macro map")
        n, weight, index = following, weight+cost, index+1
    return {
        "prefix_digits": 8, "low_fuel": 3906, "modulus": 6561,
        "tail_values": 27, "rows": rows,
        "rows_sha256": sample_digest(rows),
        "verified_main_prefix_length": index,
        "verified_endpoint_bits": n.bit_length(),
        "verified_residue_prefix_sha256": residues.hexdigest(),
        "verification": "Exact half-orbit computation and independent full search.step replay; no cached residues",
    }


def load_corpus(path: Path) -> tuple[tuple[tuple[int, int], ...], dict]:
    """Recompute all labels and the prefix digest before returning negatives.

    The cost of this regeneration belongs inside a search worker's budget.
    Hashes alone are never used as evidence that a label is valid.
    """
    if path.stat().st_size > 2 * 1024**2:
        raise ValueError("negative corpus exceeds its 2 MiB artifact budget")
    raw = path.read_bytes()
    supplied = json.loads(raw)
    bounds = supplied["inclusive_fuel_range"]
    if len(bounds) != 2 or bounds[0] != 0:
        raise ValueError("negative corpus must start at fuel zero")
    expected = build_corpus(bounds[1])
    for key, value in expected.items():
        if supplied.get(key) != value:
            raise ValueError("negative corpus disagrees with exact regeneration: " + key)
    fuels = {row["fuel"] for row in expected["negative_samples"]}
    pumping = None
    if "pumping_family" in supplied:
        pumping = build_pumping_family()
        if supplied["pumping_family"] != pumping:
            raise ValueError("targeted negative family disagrees with exact regeneration")
        fuels.update(row["fuel"] for row in pumping["rows"])
    points = tuple((fuel, 8) for fuel in sorted(fuels))
    reference = {
        "file": path.name,
        "file_sha256": hashlib.sha256(raw).hexdigest(),
        "negative_samples_sha256": expected["negative_samples_sha256"],
        "prefix_sha256": expected["prefix"]["sha256"],
        "inclusive_fuel_range": bounds,
        "negative_count": len(points),
        "base_negative_count": expected["negative_count"],
        "positive_samples_generated": 0,
        "validation": "Exact regeneration and full macro-step replay completed before use",
    }
    if pumping is not None:
        reference["pumping_family"] = {
            "prefix_digits": 8, "low_fuel": 3906, "modulus": 6561,
            "tail_values": 27, "rows_sha256": pumping["rows_sha256"],
            "residue_prefix_sha256": pumping["verified_residue_prefix_sha256"],
        }
    reference["teaching_points_sha256"] = hashlib.sha256(
        json.dumps(points, separators=(",", ":")).encode("ascii")).hexdigest()
    return points, reference


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10000)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--write-prefix", type=Path)
    parser.add_argument("--include-pumping-family", action="store_true",
                        help="also verify the 27 targeted fuels 3906+6561*q, q=0..26")
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    began = time.monotonic()
    if args.verify:
        points, reference = load_corpus(args.verify)
        print(json.dumps({"negative_count": len(points), "reference": reference,
                          "seconds": time.monotonic()-began}, indent=2))
        return
    if args.output is None or args.output.exists():
        parser.error("--output must name a new file")
    data = build_corpus(args.limit, args.write_prefix)
    if args.include_pumping_family:
        data["pumping_family"] = build_pumping_family()
    data["provenance"] = {
        "generator_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "search_step_sha256": hashlib.sha256(Path(__file__).with_name("search.py").read_bytes()).hexdigest(),
        "solver_queries": 0,
    }
    args.output.write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps({"negative_count": data["negative_count"], "counts": data["counts"],
                      "prefix": data["prefix"], "seconds": time.monotonic()-began}, indent=2))


if __name__ == "__main__":
    main()
