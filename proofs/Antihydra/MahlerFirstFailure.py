"""Reproduce the first-failure relaxation with exact rational and integer arithmetic."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor

from MahlerSeedHarmonic import upper_bound


def certificate(scores):
    """Longest excess of a finite path, for twice the score and switch price 4317."""
    weights = [
        2 * (s - 10473 + 472 * (w % 2)) + 4317 * ((w ^ (w // 2)) & 1)
        for w, s in enumerate(scores)
    ]
    potential = [0] * 1024
    for steps in range(1025):
        updated = [
            max(potential[u], *(weights[w] + potential[w // 2] for w in (u, 1024 + u)))
            for u in range(1024)
        ]
        if updated == potential:
            break
        potential = updated
    else:
        raise ValueError("positive cycle")
    assert all(potential[w % 1024] >= weights[w] + potential[w // 2] for w in range(2048))
    assert min(potential) == 0 and max(potential) == 62873
    assert sum(weights[1 << j] for j in range(11)) == 0
    return potential, steps


def lower_score(w):
    """Floor of a rational trigonometric minorant on the whole eleven-bit cylinder."""
    b = Q(13, 10)
    left = Q(2 * (w & 1), 3) + sum(
        Q((w >> j) & 1, 9) * Q(2, 3) ** (j - 1) for j in range(1, 11))
    right = left + Q(2, 3) ** 10 / 3
    quadrant = floor(2 * (left + right) + Q(1, 2))
    a, z = 2 * left - Q(quadrant, 2), 2 * right - Q(quadrant, 2)
    lo = min(Q(31415, 10000) * a, Q(31416, 10000) * a)
    hi = max(Q(31415, 10000) * z, Q(31416, 10000) * z)
    assert -1 <= lo <= hi <= 1
    radius, distance = max(-lo, hi), max(lo, -hi, 0)
    error = 5 * radius ** 4 / 96
    cl, cu = 1 - radius ** 2 / 2, 1 - distance ** 2 / 2 + error
    sl, su = lo - lo ** 3 / 6 - error, hi - hi ** 3 / 6 + error
    return floor(10000 * [cl + b * sl, b * cl - su, -cu - b * su,
                          sl - b * cu, cl + b * sl][quadrant])


def short_blocks(scores):
    for blocks, expected in [((9, 5, 3), (37445, 33359)), ((5, 3), (38442, 34194))]:
        totals = []
        prices = ((0, 78, 250), (1341, 1324, 1244), (2515, 2170, 1650))
        ids = {9: 0, 5: 1, 3: 2}
        for a, b, c in product(blocks, repeat=3):
            bits = a + 64 * b + 4096 * c
            words = [(bits >> j) % 2048 for j in range(6)]
            upper, lower = sum(scores[w] for w in words), sum(lower_score(w) for w in words)
            totals.append((upper, lower))
            assert 69233 + prices[ids[b]][ids[c]] <= 2 * lower + prices[ids[a]][ids[b]]
        minima = tuple(map(min, zip(*totals)))
        assert minima == expected
        print("six-step alphabet", blocks, "minimum upper and lower score sums", minima)


if __name__ == "__main__":
    scores = [ceil(10000 * upper_bound(w)) for w in range(2048)]
    potential, steps = certificate(scores)
    assert (scores[0], scores[2047]) == (10473, 10001)
    assert sum(scores[(1 << j) - 1] - scores[2047] for j in range(1, 11)) == -81687
    print("potential iterations", steps, "range", min(potential), max(potential))
    print("sharp scores on homogeneous words", scores[0], scores[2047])
    short_blocks(scores)
