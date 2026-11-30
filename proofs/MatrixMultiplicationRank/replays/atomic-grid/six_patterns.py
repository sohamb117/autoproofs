"""Classify the three 3-by-3 supports when each contains six nonzero entries."""
from itertools import combinations, permutations, product

N = range(3)
PERMS = tuple(permutations(N))


def bit(mask, i, j):
    return (mask >> (3 * i + j)) & 1


def permute(mask, rows, cols):
    return sum(bit(mask, rows[i], cols[j]) << (3 * i + j) for i, j in product(N, repeat=2))


def possible(x, y, z):
    edges = ({(k, j) for k, j in product(N, repeat=2) if bit(x, k, j)},
             {(l, k) for l, k in product(N, repeat=2) if bit(y, l, k)},
             {(j, l) for j, l in product(N, repeat=2) if bit(z, j, l)})
    triangles = [(j, k, l) for j, k, l in product(N, repeat=3)
                 if (k, j) in edges[0] and (l, k) in edges[1] and (j, l) in edges[2]]
    # Each pairwise intersection consists of at most one term.
    for i in N:
        if len({(t[i-1], t[i]) for t in triangles}) != len(triangles):
            return False
    # The union of the specified pairwise overlaps at one atom fits in its three terms.
    for axis in N:
        for j in N:
            degree = sum(v == j for _, v in edges[axis]) + sum(u == j for u, _ in edges[axis-1])
            if degree - sum(t[axis] == j for t in triangles) > 3:
                return False
    return True


def orbit(x, y, z):
    return {(permute(x, b, a), permute(y, c, b), permute(z, a, c))
            for a, b, c in product(PERMS, repeat=3)}


def classify():
    masks = [sum(1 << i for i in entries) for entries in combinations(range(9), 6)]
    masks = [m for m in masks if any(all(bit(m, i, p[i]) for i in N) for p in PERMS)]
    representatives = {min(permute(m, a, b) for a, b in product(PERMS, repeat=2))
                       for m in masks}
    accepted = {(x, y, z) for x in representatives for y, z in product(masks, repeat=2)
                if possible(x, y, z)}
    triangular = sum(1 << (3*i+j) for i, j in product(N, repeat=2) if i >= j)
    hollow = sum(1 << (3*i+j) for i, j in product(N, repeat=2) if i != j)
    orbits = [orbit(a, a, a) for a in (triangular, hollow)]
    assert orbits[0].isdisjoint(orbits[1])
    assert accepted == {t for o in orbits for t in o if t[0] in representatives}
    assert len(masks) == 78 and len(representatives) == 4
    assert list(map(len, orbits)) == [216, 36]
    print("78 masks; 4 first-mask representatives; two orbits of sizes 216 and 36.")


if __name__ == "__main__":
    classify()
