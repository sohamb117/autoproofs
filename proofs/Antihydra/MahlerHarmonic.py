"""Exact certificate for the first harmonic at the half scale (Python 3)."""

from fractions import Fraction as Q
from math import ceil, floor

LENGTH = 11
STATES = 2**(LENGTH-1)
SCALE = 10_000
PI_LOWER, PI_UPPER = Q(31415, 10000), Q(31416, 10000)


def harmonic_interval(word):
    bit = word % 2
    # 3*half_n = 2*e_n + f_(n+1), f_m=(e_m+2*f_(m+1))/3.
    left = Q(2*bit, 3) + sum(Q((word >> j) % 2, 9)*Q(2, 3)**(j-1)
                              for j in range(1, LENGTH))
    right = left + Q(2, 3)**(LENGTH-1)/3
    quadrant = round(2*(left+right))
    l, r = 2*left-Q(quadrant, 2), 2*right-Q(quadrant, 2)
    lo = min(PI_LOWER*l, PI_UPPER*l)
    hi = max(PI_LOWER*r, PI_UPPER*r)
    assert -1 <= lo <= hi <= 1
    radius, distance = max(-lo, hi), max(lo, -hi, 0)
    error = 5*radius**4/96
    cos_lo, cos_hi = 1-radius**2/2, 1-distance**2/2+error
    sin_lo, sin_hi = lo-lo**3/6-error, hi-hi**3/6+error
    # Rotate the reduced angle by quadrant*pi/2.
    low = [cos_lo+2*sin_lo, 2*cos_lo-sin_hi, -cos_hi-2*sin_hi,
           sin_lo-2*cos_hi, cos_lo+2*sin_lo][quadrant]
    high = [cos_hi+2*sin_hi, 2*cos_hi-sin_lo, -cos_lo-2*sin_lo,
            sin_hi-2*cos_lo, cos_hi+2*sin_hi][quadrant]
    if word == 0:
        assert right <= Q(1, 4)
        low = 1  # cos(theta)+2*sin(theta) >= 1 on the first quadrant.
    return low, high


def edge_weight(word):
    low, _ = harmonic_interval(word)
    return floor(SCALE * (3*(word % 2) + 2*low-2))


def certificate():
    edges = [edge_weight(word) for word in range(2*STATES)]
    potential = [0]*STATES
    for _ in range(STATES):
        following = potential.copy()
        for word, cost in enumerate(edges):
            before, after = word % STATES, word // 2
            following[after] = min(following[after], potential[before]+cost)
        if following == potential:
            break
        potential = following
    for word, cost in enumerate(edges):
        assert potential[word//2] - potential[word % STATES] <= cost
    return potential


def seed_state():
    height = 8
    state = 0
    for j in range(LENGTH-1):
        state += (1-height%2) << j
        height = 3*height//2
    return state


def seed_digits(length):
    """Exact blocks: T^40(2^40 q+r) = 3^40 q+T^40(r)."""
    height = 8
    mask = 2**40-1
    power = 3**40
    digits = bytearray()
    while len(digits) < length:
        residue = height & mask
        for _ in range(40):
            digits.append(1-residue%2)
            residue += residue//2
        height = (height >> 40)*power + residue
    return digits


def verify_seed(limit):
    """Enclose every projected partial sum through this limit."""
    upper = [ceil(SCALE*harmonic_interval(w)[1]) for w in range(2*STATES)]
    digits = seed_digits(limit+LENGTH)
    word = sum(digits[j] << j for j in range(LENGTH))
    total = 0
    last_failure = 0
    max_after_1024 = Q(-4)
    peak = 0
    for n in range(limit):
        total += upper[word]
        word = word//2 + (digits[n+LENGTH] << (LENGTH-1))
        count = n+1
        if 2*total > SCALE*count-71946:
            last_failure = count
        if count >= 1024 and total*max_after_1024.denominator > SCALE*count*max_after_1024.numerator:
            max_after_1024 = Q(total, SCALE*count)
            peak = count
    print(f"Last failure of sufficient upper certificate: {last_failure}")
    print(f"Maximum certified prefix-average upper bound from 1024: {max_after_1024} at {peak}")
    print(f"Endpoint upper bound: {Q(total, SCALE*limit)}")
    evens = sum(digits[:limit])
    print(f"Exact endpoint evens {evens}, credit {3*evens-limit}, free extension {3*evens}")
    return last_failure, max_after_1024, peak, total


if __name__ == "__main__":
    potentials = certificate()
    start = seed_state()
    loss = Q(potentials[start] - min(potentials), SCALE)
    print(f"{STATES} states, {2*STATES} verified edges, initial state {start}")
    print(f"minimum {min(potentials)}, initial potential {potentials[start]}, loss {loss}")
    assert loss <= 8
    import sys
    if len(sys.argv) > 1:
        verify_seed(int(sys.argv[1]))
