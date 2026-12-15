"""Check 540 binary quotient decompositions and test every two-slice tangent lift."""

from collections import Counter
from pathlib import Path


N = 9
SIZE = 1 << N
MASK = SIZE - 1
POINTS = (0, 1, 10, 11)


def project_first(a):
    """The minimum coset representative kills the pivots of 1 and 10."""
    return min(a ^ p for p in POINTS)


def outer(b, c):
    return sum(c << (N * i) for i in range(N) if b >> i & 1)


def contraction(y):
    """Contract the first index of sum e_ij (x) e_jk (x) e_ki."""
    total = 0
    for i in range(3):
        for j in range(3):
            if y >> (3 * i + j) & 1:
                for k in range(3):
                    total |= 1 << (N * (3 * j + k) + 3 * k + i)
    return total


def echelon(vectors):
    pivots = {}
    for value in vectors:
        while value:
            bit = value.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = value
                break
            value ^= pivots[bit]
    return sorted(pivots.items(), reverse=True)


def reduce_mod(value, basis):
    for i, pivot in basis:
        if value >> i & 1:
            value ^= pivot
    return value


def double_quotient(matrix, b, c):
    """Image in (B/<b>) tensor (C/<c>) in complementary coordinates."""
    b_pivot = b.bit_length() - 1
    c_pivot = c.bit_length() - 1
    rows = [(matrix >> (N * i)) & MASK for i in range(N)]
    rows = [row ^ c if row >> c_pivot & 1 else row for row in rows]
    pivot_row = rows[b_pivot]
    return sum((row ^ pivot_row if b >> i & 1 else row) << (N * i)
               for i, row in enumerate(rows))


def subset_sums(columns):
    values = [0]
    for column in columns:
        values += [x ^ column for x in values]
    return values


def check_representative(triples, quotient_slices, rank_ones):
    assert len(triples) == 20 and all(0 < x < SIZE for row in triples for x in row)
    # All nine 81-bit slices of the embedded quotient tensor are compared.
    actual = [0] * N
    products = []
    rich = 0
    for a, b, c in triples:
        a = project_first(a)
        assert a
        rich += any((a ^ p) in rank_ones for p in POINTS)
        m = outer(b, c)
        products.append(m)
        for i in range(N):
            if a >> i & 1:
                actual[i] ^= m
    assert actual == quotient_slices and rich >= 13
    basis = echelon(products)
    assert len(basis) == 20
    # The three independent-of-lift affine cosets have these normal forms.
    targets = {y: reduce_mod(contraction(y), basis) for y in (1, 2, 3)}
    y_of = {v: y for y, v in targets.items()}
    assert len(y_of) == 3 and 0 not in y_of
    units = [[reduce_mod(1 << (N * i + j), basis) for j in range(N)] for i in range(N)]
    column_lists = [[0] * N]
    counts = Counter()
    for b in range(1, SIZE):
        bit = (b & -b).bit_length() - 1
        columns = [u ^ v for u, v in zip(units[bit], column_lists[b ^ (1 << bit)])]
        column_lists.append(columns)
        # Index c is its binary mask, so this scans all 511 nonzero right factors.
        for c, value in enumerate(subset_sums(columns)):
            if not c or value not in y_of:
                continue
            y = y_of[value]
            counts[y] += 1
            assert reduce_mod(contraction(y) ^ outer(b, c), basis) == 0
            image = echelon(double_quotient(m, b, c) for m in products)
            for x in ({1, 2, 3} - {y}):
                residual = double_quotient(contraction(x), b, c)
                assert reduce_mod(residual, image) != 0, (triples, y, x, b, c)
    return tuple(sorted(counts.items()))


def main():
    rank_ones = {sum(v << (3 * i) for i in range(3) if u >> i & 1)
                 for u in range(1, 8) for v in range(1, 8)}
    quotient_slices = [0] * N
    for j in range(N):
        a = project_first(1 << j)
        for i in range(N):
            if a >> i & 1:
                quotient_slices[i] ^= contraction(1 << j)
    histogram = Counter()
    source = Path(__file__).with_name('representatives.txt')
    for line in source.read_text().splitlines():
        triples = [tuple(map(int, item.split(','))) for item in line.split()]
        histogram[check_representative(triples, quotient_slices, rank_ones)] += 1
    expected = {(): 96, ((2, 1),): 132, ((2, 2),): 132, ((2, 4),): 84, ((2, 6),): 96}
    assert histogram == expected, histogram
    print('540 quotient tensors verified over F2 (729 coefficients each)')
    print('Center-count histogram:', dict(sorted(histogram.items())))
    print('1308 centers checked against both remaining slices; zero tangent lifts')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without Python optimization so the checks execute.')
    main()
