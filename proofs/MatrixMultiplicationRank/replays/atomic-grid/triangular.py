"""Reconstruct the twelve triangular atomic terms and their six-by-six-by-six residual."""
from itertools import product
import sympy as sp


def coefficients():
    parameters = sp.symbols("x y z", nonzero=True)
    shears = sp.symbols("f g h")
    transitions = [sp.Matrix([[1, 0, 0], [1, 1, 0], [v, 1, 1]]) for v in parameters]
    identity = sp.eye(3)
    pairs = list(product(range(3), repeat=2))
    bases = []
    for matrix, shear in zip(transitions, shears):
        bases.append([identity, sp.Matrix([[1, 0, 0], [-1, 1, 0], [shear, 0, 1]]),
                      matrix.inv()])
    duals = [[b.inv() for b in axis] for axis in bases]

    def evaluations(axis, column, row):
        return [(transitions[axis][q, :] * column)[0] * row[p] for p, q in pairs]

    terms = []
    for j in range(3):
        terms.append((1, [evaluations(i, identity[:, j], transitions[(i+1) % 3][j, :])
                          for i in range(3)]))

    for i in range(3):
        n, p = (i+1) % 3, (i+2) % 3
        for j in range(3):
            for k in range(j+1, 3):
                factors = [None] * 3
                factors[i] = evaluations(i, identity[:, j], duals[n][j][k, :])
                factors[n] = evaluations(n, identity[:, k], transitions[p][j, :])
                factors[p] = evaluations(p, bases[p][k][:, j], transitions[i][k, :])
                terms.append((1 / transitions[i][k, j], factors))

    off = [idx for idx, (p, q) in enumerate(pairs) if p != q]
    residual = {}
    boundary_count = 0
    for a, b, c in product(range(9), repeat=3):
        p, q = pairs[a]
        r, s = pairs[b]
        u, v = pairs[c]
        target = transitions[0][q, u] * transitions[1][s, p] * transitions[2][v, r]
        error = sp.expand(target - sum(scale * fs[0][a] * fs[1][b] * fs[2][c]
                                        for scale, fs in terms))
        if a in off and b in off and c in off:
            residual[off.index(a), off.index(b), off.index(c)] = error
        else:
            assert error == 0, ((a, b, c), error)
            boundary_count += 1
    assert boundary_count == 513 and len(residual) == 216
    return parameters, shears, residual


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--residual", action="store_true", help="print the 216 symbolic entries")
    args = parser.parse_args()
    params, shears, residual = coefficients()
    print("513 boundary identities hold symbolically; residual has shape (6, 6, 6).")
    if args.residual:
        for coord, value in residual.items():
            print(*coord, value)
