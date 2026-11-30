"""Rational enclosures of two real-place statistics under fair parity digits."""

from fractions import Fraction as Q
from math import ceil, factorial, floor

PRECISION = 10**15
PI_APPROX = Q(314159265359, 10**11)
PI_ERROR = Q(1, 10**11)
COS_ERROR = Q(22, 7)**26 / factorial(26) + PI_ERROR


def rounded(low, high):
    """Round an interval outward to a common rational grid."""
    return Q(floor(PRECISION * low), PRECISION), Q(ceil(PRECISION * high), PRECISION)


def cosine(turns):
    """Enclose cos(pi * turns) using |turns| <= 1 and the order-25 Taylor bound."""
    assert abs(turns) <= 1
    square = (turns * PI_APPROX)**2
    term = total = Q(1)
    for j in range(1, 13):
        term *= -square / ((2*j - 1) * (2*j))
        total += term
    return rounded(total - COS_ERROR, total + COS_ERROR)


def product(first, second):
    values = [a*b for a in first for b in second]
    return rounded(min(values), max(values))


def four_steps(x):
    for _ in range(4):
        x = 3*x//2
    return x


def fair_kernel():
    residues = [four_steps(r) for r in range(16)]
    low = high = Q(1)
    length = 16
    for k in range(1, 32):
        # Center the phase at the middle of the first base-81 cell.
        group = [cosine(Q(2*((k*(r-1)+40) % 81-40), 81)) for r in residues]
        interval = tuple(sum(bounds)/16 for bounds in zip(*group))
        for j in range(length):
            interval = product(interval, cosine(Q(k, 243)*Q(2, 3)**j))
        tail = Q(9, 10)*(Q(22, 7)*k/243)**2 * Q(2, 3)**(2*length)
        term_low, term_high = product(interval, (1-tail, 1))
        weight = 2*(1-Q(k, 32))
        low += weight * term_low
        high += weight * term_high
    return rounded(low/32, high/32)


def fair_harmonic():
    # The independent leading bit contributes 1/2 after factoring out the phase.
    result = (Q(1, 2), Q(1, 2))
    for j in range(16):
        result = product(result, cosine(Q(2, 3)**j/9))
    tail = Q(9, 10)*(Q(22, 7)/9)**2 * Q(2, 3)**32
    return product(result, (1-tail, 1))


if __name__ == "__main__":
    bounds = fair_harmonic()
    print("First harmonic:", *bounds)
    assert Q(447, 1000) < bounds[0] <= bounds[1] < Q(448, 1000)
    lower, upper = fair_kernel()
    print(lower, upper)
    assert Q(98511, 10**6) < lower <= upper < Q(98513, 10**6)
