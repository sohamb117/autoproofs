"""Verify the finite integer inputs for the seed-eight residual minimum.

Run with the 2^30-round little-endian stream emitted by MahlerSeedHarmonic.cpp.
NumPy is used only for integer prefix sums on bounded chunks.
"""

from hashlib import sha256
from pathlib import Path
import sys

import numpy as np


HORIZON = (1 << 30) + 9
TRACE_DIGEST = "38f45fa9bed601a31ec0ccbcceee45b5fcecc6e4381c1afc614bfd45d7ed48fd"


def audit(path: Path) -> tuple[int, int, int, int]:
    if path.stat().st_size != HORIZON // 8 + 1:
        raise ValueError("unexpected packed trace length")
    digest = sha256()
    time = 0
    credit = 0
    minimum = HORIZON
    first_minimum = 0
    final_bit = None
    with path.open("rb") as stream:
        while data := stream.read(65536):
            digest.update(data)
            bits = np.unpackbits(np.frombuffer(data, dtype=np.uint8), bitorder="little")
            length = min(len(bits), HORIZON - time)
            if length < len(bits):
                final_bit = int(bits[length])
            if length == 0:
                continue
            increments = 3 * bits[:length].astype(np.int8) - 1
            values = np.cumsum(increments, dtype=np.int64) + credit
            # values[i] is the credit at time time+i+1. The minimum starts at two.
            start = max(0, 1 - time)
            index = start + int(values[start:].argmin())
            if values[index] < minimum:
                minimum = int(values[index])
                first_minimum = time + index + 1
            credit = int(values[-1])
            time += length
    if digest.hexdigest() != TRACE_DIGEST:
        raise ValueError("trace differs from the published replay")
    if time != HORIZON or final_bit is None:
        raise ValueError("incomplete parity trace")
    return minimum, first_minimum, credit, final_bit


if __name__ == "__main__":
    result = audit(Path(sys.argv[1]))
    print("minimum from round two, first attainment, endpoint credit, endpoint bit")
    print(*result)
    if result != (4, 2, 536880530, 1):
        raise ValueError("integer checkpoint mismatch")
