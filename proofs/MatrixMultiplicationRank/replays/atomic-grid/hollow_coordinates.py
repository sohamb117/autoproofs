"""Recover the binary hollow residual from all 729 multiplication coefficients."""
from collections import Counter
from itertools import permutations, product

E = [1 << i for i in range(3)]
H = [7 ^ e for e in E]
W = 7
# Each input or rank-one coefficient is an ordered pair (column, row).
A = [(E[i], E[i] ^ E[(i + 1) % 3]) for i in range(3)]
B = [(E[i], E[(i + 1) % 3]) for i in range(3)]
ATOMS = list(zip(E, H))
INPUTS = A + B + ATOMS


def dot(u, v):
    return (u & v).bit_count() % 2


def matrix_rank(rows):
    basis = {}
    for value in rows:
        while value:
            pivot = value.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]
    return len(basis)


def pairing(coefficient, test):
    x, alpha = coefficient
    y, xi = test
    return dot(xi, x) * dot(alpha, y)


def multiply(left, middle, right):
    x, alpha = left
    y, beta = middle
    z, gamma = right
    return dot(alpha, z) * dot(beta, x) * dot(gamma, y)


def term_value(term, tests):
    a, b, c = (pairing(q, t) for q, t in zip(term, tests))
    return a * b * c


def packed(matrix):
    x, alpha = matrix
    return sum(dot(x, E[i]) * dot(alpha, E[j]) << (3 * i + j)
               for i, j in product(range(3), repeat=2))


assert matrix_rank(map(packed, INPUTS)) == 9
triangles = [((E[j], H[l]), (E[k], H[j]), (E[l], H[k]))
             for j, k, l in permutations(range(3))]
singletons = []
for j in range(3):
    # The third coefficient evaluates to delta_j on the atoms and zero on A+B.
    term = ((E[j], E[j]), (W, H[j]), (E[(j + 2) % 3], E[j]))
    assert [pairing(term[0], t) for t in A + B] == [int(i == j) for i in range(6)]
    assert [pairing(term[1], t) for t in A + B] == [int(i >= 3 and i != j + 3) for i in range(6)]
    assert [pairing(term[2], t) for t in INPUTS] == [int(i == j + 6) for i in range(9)]
    singletons.extend([term, term[1:] + term[:1], term[2:] + term[:2]])

residual = {}
boundary = 0
for indices in product(range(9), repeat=3):
    tests = [INPUTS[i] for i in indices]
    value = (multiply(*tests) + sum(term_value(t, tests) for t in triangles + singletons)) % 2
    if max(indices) >= 6:
        assert value == 0, indices
        boundary += 1
    else:
        residual[indices] = value
packed_slices = tuple(sum(residual[i, j, k] << (6*j + k) for j, k in product(range(6), repeat=2))
                      for i in range(6))
assert packed_slices == (4479579095, 23622678999, 43317735, 4294983702, 264513, 33599616)
assert boundary == 513 and len(residual) == 216
assert all(value == residual[j, k, i] for (i, j, k), value in residual.items())
assert all(residual[i, j, k] == 1 and residual[3+i, 3+j, 3+k] == 0
           for i, j, k in product(range(3), repeat=3))
for j, k in product(range(6), range(3)):
    assert residual[3+k, j, k] == 0
    assert sum(residual[3+i, j, k] for i in range(3)) % 2 == int(j < 3 or j == 3 + k)

# At the sum of the three B inputs, only the three variable first factors
# survive. The other variable factors have E or H at this input, both zero.
slice_ranks = []
for mask in range(8):
    rows = []
    for j in range(6):
        row = 0
        for k in range(6):
            v = sum(residual[3+i, j, k] for i in range(3)) % 2
            if j < 3 and k >= 3 and (mask >> j) & 1 and k - 3 != j:
                v ^= 1
            row |= v << k
        rows.append(row)
    slice_ranks.append(matrix_rank(rows))
assert Counter(slice_ranks) == {5: 6, 6: 2}
print('729 coefficients, 513 zero boundary entries, 216 residual entries; slice ranks', slice_ranks)
