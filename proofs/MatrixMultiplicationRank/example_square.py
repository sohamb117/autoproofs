"""Extract the scheme-28 six-term slice space used in Example28.lean.

Run python3 example_square.py all_schemes.txt with the pinned concatenated corpus.
Both scheme numbers and term numbers start at zero.
"""
from fractions import Fraction
from itertools import islice
from pathlib import Path
import sys

SCHEME = 28
TERMS = (0, 1, 2, 7, 15, 20)


def row_basis(rows):
    rows = [list(map(Fraction, row)) for row in rows]
    rank = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        base = [x / rows[rank][col] for x in rows[rank]]
        for i, row in enumerate(rows):
            if i != rank:
                rows[i] = [x - row[col]*y for x, y in zip(row, base)]
        rows[rank] = base
        rank += 1
    return rows[:rank]


def factors(line):
    values = list(map(int, line.split()))
    if len(values) == 414:
        values = [Fraction(n, d) for n, d in zip(values[::2], values[1::2])]
    assert len(values) == 207
    columns = [values[9*t:9*t+9] for t in TERMS]
    return row_basis(zip(*columns))


def main(path):
    with Path(path).open() as source:
        header = next(islice(source, 4*SCHEME, None))
        assert header.strip() == "3 3 3 23"
        a, b, c = [factors(line) for line in islice(source, 3)]
    assert (len(a), len(b), len(c)) == (4, 5, 4)
    expected = [
        ["x0+x3", "0", "-x4", "x3"],
        ["0", "x1", "0", "0"],
        ["-x3", "0", "x2+x4", "-x3"],
        ["0", "0", "0", "x3"],
    ]
    for i, row in enumerate(c):
        entries = []
        for col in a:
            coeff = [sum(r*s*t for r, s, t in zip(row, col, top)) for top in b]
            assert all(x in (-1, 0, 1) for x in coeff)
            form = "".join(f"{'+' if x==1 else '-'}x{k}" for k,x in enumerate(coeff) if x)
            entries.append(form.lstrip("+") or "0")
        assert entries == expected[i]
        print(" ".join(entries))


if __name__ == "__main__":
    main(sys.argv[1])
