"""Read true generation sizes and leading odd runs from the seed-eight parity replay.

Supply the packed little-endian trace emitted by MahlerSeedHarmonic.cpp and its
exponent. The existing billion-round digest is checked at exponent 30.
"""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path


BILLION_DIGEST = "38f45fa9bed601a31ec0ccbcceee45b5fcecc6e4381c1afc614bfd45d7ed48fd"


def hits(data: bytes, start: int, stop: int) -> int:
    first, shift = divmod(start, 8)
    end, extra = divmod(stop, 8)
    if first == end:
        return ((data[first] >> shift) & ((1 << (stop - start)) - 1)).bit_count()
    total = (data[first] >> shift).bit_count()
    total += int.from_bytes(data[first + 1:end], "little").bit_count()
    if extra:
        total += (data[end] & ((1 << extra) - 1)).bit_count()
    return total


def generations(data: bytes, horizon: int):
    index, start, width = 0, 0, 1
    while width and start + width <= horizon:
        fertile = hits(data, start, start + width)
        lead = 0
        while lead < width:
            absolute = start + lead
            if data[absolute // 8] & (1 << (absolute % 8)):
                break
            lead += 1
        yield index, start, width, lead, fertile, 3 * fertile
        start += width
        width = 3 * fertile
        index += 1


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path)
    parser.add_argument("exponent", type=int, choices=range(3, 31))
    args = parser.parse_args()
    data = args.trace.read_bytes()
    horizon = 1 << args.exponent
    if len(data) != horizon // 8 + 2:
        raise ValueError("unexpected trace length")
    digest = sha256(data).hexdigest()
    if args.exponent == 30 and digest != BILLION_DIGEST:
        raise ValueError("the billion-round trace digest differs")
    print("sha256", digest)
    print("generation start width leading_odd_heights even_heights next_width")
    for fields in generations(data, horizon):
        print(*fields)
