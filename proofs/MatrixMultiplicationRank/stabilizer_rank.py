"""Exact infinitesimal pointwise stabilizer in PGL(3)^3 of ternary product lines."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from pathlib import Path


def first_scheme(path):
    """Read the first formula in the four-line corpus format used by the project."""
    with path.open() as stream:
        height, inner, width, count = map(int, stream.readline().split())
        if (height, inner, width) != (3, 3, 3) or count < 1:
            raise ValueError("expected a 3 3 3 r header with r positive")
        axes = []
        for _ in range(3):
            raw = list(map(int, stream.readline().split()))
            if len(raw) == 18 * count:
                raw = [Fraction(n, d) for n, d in zip(raw[::2], raw[1::2])]
            if len(raw) != 9 * count:
                raise ValueError("expected 9r integers or numerator-denominator pairs")
            axes.append([raw[i:i + 9] for i in range(0, len(raw), 9)])
    return list(zip(*axes))


def schoolbook():
    units = [[int(i == j) for j in range(9)] for i in range(9)]
    return [(units[3*i+j], units[3*j+k], units[3*k+i])
            for i, j, k in product(range(3), repeat=3)]


def infinitesimal_rows(terms):
    # For each generator use the unique representative with (2,2)-entry zero
    # modulo scalar matrices. Eight directions per matrix give 24 columns.
    for term in terms:
        for axis, factor in enumerate(term):
            pivot = next((i for i, val in enumerate(factor) if val), None)
            if pivot is None:
                raise ValueError("a zero factor does not define a projective line")
            derivative = [[0] * 24 for _ in range(9)]
            for i, j, k in product(range(3), repeat=3):
                if 3*i+k != 8:
                    derivative[3*i+j][8*axis+3*i+k] += factor[3*k+j]
                if 3*k+j != 8:
                    derivative[3*i+j][8*((axis+1) % 3)+3*k+j] -= factor[3*i+k]
            for j in range(9):
                if j != pivot:
                    yield [factor[pivot]*v - factor[j]*w
                           for v, w in zip(derivative[j], derivative[pivot])]


def exact_rank(rows):
    basis = {}
    for entries in rows:
        row = list(map(Fraction, entries))
        for i, val in enumerate(row):
            if not val:
                continue
            if i not in basis:
                basis[i] = [v / val for v in row[i:]]
                break
            for j, v in enumerate(basis[i], i):
                row[j] -= val * v
        if len(basis) == 24:
            break
    return len(basis)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    sources = parser.add_mutually_exclusive_group(required=True)
    sources.add_argument('--scheme', type=Path)
    sources.add_argument('--schoolbook', action='store_true')
    args = parser.parse_args()
    terms = schoolbook() if args.schoolbook else first_scheme(args.scheme)
    rank = exact_rank(infinitesimal_rows(terms))
    print(f'{len(terms)} products, linear rank {rank}, stabilizer dimension {24-rank}')
