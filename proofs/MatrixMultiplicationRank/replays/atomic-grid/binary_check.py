"""Check the binary triangular obstruction with integer arithmetic and no optimizer."""
from itertools import combinations, product
from math import comb
from pathlib import Path
import json
from triangular import coefficients


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            index = row.bit_length() - 1
            if index not in pivots:
                pivots[index] = row
                break
            row ^= pivots[index]
    return len(pivots)


def parity(x, y):
    return (x & y).bit_count() % 2


def all_sums(vectors):
    result = [0]
    for v in vectors:
        result += [x ^ v for x in result]
    return result


def matrix_slice(matrices, mask):
    rows = [0] * 6
    for i, matrix in enumerate(matrices):
        if mask >> i & 1:
            rows = [r ^ s for r, s in zip(rows, matrix)]
    return rows


def koszul_rank(matrices):
    d = len(matrices)
    p = (d - 1) // 2
    lows = list(combinations(range(d), p))
    rows = []
    for triple in combinations(range(d), p + 1):
        block = [0] * 6
        for k in triple:
            col = lows.index(tuple(i for i in triple if i != k))
            for j, vector in enumerate(matrices[k]):
                block[j] ^= vector << (6 * col)
        rows.extend(block)
    return rank(rows)


def lower_bound(matrices, basis):
    d = len(basis)
    assert 1 <= d <= 5 and all(0 < b < 64 for b in basis) and rank(basis) == d
    restricted = [matrix_slice(matrices, u) for u in basis]
    denom = 1 << (d - 1)
    total = sum(rank(matrix_slice(matrices, u)) for u in all_sums(basis))
    left = rank([row for a in restricted for row in a])
    right = rank([sum(((row >> col) & 1) << j for j, row in enumerate(a))
                  for a in restricted for col in range(6)])
    bound = max(left, right, (total + denom - 1) // denom)
    if d in (3, 5):
        pure = comb(d - 1, (d - 1) // 2)
        bound = max(bound, (koszul_rank(restricted) + pure - 1) // pure)
    return bound


def check_tree(tree, constraints, path=()):
    if isinstance(tree, dict):
        a, limit = tree['split']
        assert 1 <= a < 64 and isinstance(limit, int)
        row = [int(a == j) for j in range(1, 64)]
        left = check_tree(tree['le'], constraints, path + ((row, limit),))
        right = check_tree(tree['ge'], constraints, path + (([-z for z in row], -limit-1),))
        return left + right
    weights = [0] * 63
    total = 0
    for index, multiplier in tree:
        assert isinstance(multiplier, int) and multiplier > 0
        row, limit = constraints[index] if index >= 0 else path[-1-index]
        weights = [w + multiplier * x for w, x in zip(weights, row)]
        total += multiplier * limit
    assert min(weights) > 0 and total < 10 * min(weights), (min(weights), total)
    return 1


def check():
    pars, shears, symbolic = coefficients()
    certs = json.loads(Path(__file__).with_name('binary-covers.json').read_text())
    assert set(certs) == {'000', '001', '011', '111'}
    total_leaves = 0
    for bits, cert in certs.items():
        point = dict(zip(pars + shears, (1, 1, 1) + tuple(map(int, bits))))
        tensor = {ijk: int(value.subs(point)) % 2 for ijk, value in symbolic.items()}
        axis = cert['axis']
        matrices = [[sum(tensor[tuple((i,j,k)[(s-axis)%3] for s in range(3))] << k
                         for k in range(6)) for j in range(6)] for i in range(6)]
        constraints = []
        for U, lb in cert['subspaces']:
            assert lower_bound(matrices, U) >= lb
            constraints.append(([int(not any(parity(a,u) for u in U)) for a in range(1,64)], 10-lb))
        leaves = check_tree(cert['proof'], constraints)
        total_leaves += leaves
        print(f"{bits}: {len(constraints)} restriction bounds, {leaves} exact cover leaves.")
        # Check the cyclic reduction against independently evaluated tensor entries.
        for shift in (1, 2):
            hs = tuple(map(int, bits))
            newpoint = dict(zip(pars + shears, (1,1,1) + hs[shift:] + hs[:shift]))
            for ijk in product(range(6), repeat=3):
                newijk = ijk[shift:] + ijk[:shift]
                assert tensor[ijk] == int(symbolic[newijk].subs(newpoint)) % 2
    print(f"All eight binary specializations require at least 11 residual terms ({total_leaves} leaves).")


if __name__ == '__main__':
    check()
