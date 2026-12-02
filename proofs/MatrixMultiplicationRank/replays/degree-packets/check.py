"""Exact finite test for two arrow-degree triples on three 3-dimensional spaces.

Grades are integers modulo the indicated common denominator. A word records
packet 0 or 1 at each successive A, B and C arrow. A cycle consuming t trips
has imbalance (#A1 - #C1, #B1 - #C1).
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd


def determinant(a, b):
    return a[0] * b[1] - a[1] * b[0]


def positive_three(a, b, c):
    weights = (determinant(b, c), determinant(c, a), determinant(a, b))
    if min(weights) > 0 or max(weights) < 0:
        return tuple(map(abs, weights))
    return None


def balanced(points):
    if (0, 0) in points:
        return True
    for a, b in combinations(points, 2):
        if determinant(a, b) == 0 and a[0] * b[0] + a[1] * b[1] < 0:
            return True
    return any(positive_three(a, b, c) for a, b, c in combinations(points, 3))


def cycle_classes():
    return sorted({(t, (x-z, y-z)) for t in range(1, 4)
                   for x, y, z in product(range(t+1), repeat=3)})


def phase_solutions(triple, q):
    """Solve the first two congruences, then impose the third."""
    (t, (x, y)), (s, (z, h)), (r, (i, j)) = triple
    det = x*h - y*z
    assert det
    sign = 1 if det > 0 else -1
    modulus = q * abs(det)
    delta = abs(det)
    for a, b in product(range(abs(det)), repeat=2):
        u = sign * ((-t+q*a)*h - (-s+q*b)*y) % modulus
        v = sign * (x*(-s+q*b) - z*(-t+q*a)) % modulus
        assert (t*delta + x*u + y*v) % modulus == 0
        assert (s*delta + z*u + h*v) % modulus == 0
        if (r*delta + i*u + j*v) % modulus:
            continue
        scale = gcd(delta, u, v)
        yield modulus//scale, u//scale, v//scale


def possible_phases():
    phases = defaultdict(set)
    short_orders = set()
    degree_max = 0
    classes = cycle_classes()
    assert len(classes) == 63
    for triple in combinations(classes, 3):
        weights = positive_three(*(p for t, p in triple))
        if weights is None:
            continue
        degree = sum(w*t for w, (t, p) in zip(weights, triple)) // gcd(*weights)
        degree_max = max(degree_max, degree)
        for q in range(10, degree+1):
            if degree % q:
                continue
            phases[q].update(phase_solutions(triple, q))
            lengths = sorted(t for t, p in triple)
            if lengths[-1] <= 2:
                assert lengths[1] == 2
                short_orders.add(q)
    assert degree_max == 66
    return phases, short_orders


def steps(q, params):
    m, u, v = params
    return ((0, u), (0, v), (m//q, (m//q - u - v) % m))


def trace_word(bits, arrow, modulus):
    """Simple grade cycle from grade 0; a return is allowed only at the end."""
    states = [set(), set(), set()]
    current = 0
    for i, bit in enumerate(bits):
        axis = i % 3
        if current in states[axis]:
            return None
        states[axis].add(current)
        current = (current + arrow[axis][bit]) % modulus
    return states if current == 0 else None


def word_counts(bits):
    a, b, c = (sum(bits[i::3]) for i in range(3))
    return a-c, b-c


def simple_imbalances(states, arrow, modulus):
    found = set()

    def visit(axis, grade, seen, counts, start):
        for bit, offset in enumerate(arrow[axis]):
            nxt = (axis+1) % 3, (grade+offset) % modulus
            if nxt[1] not in states[nxt[0]]:
                continue
            updated = list(counts)
            updated[axis] += bit
            if nxt == start:
                found.add((updated[0]-updated[2], updated[1]-updated[2]))
            elif nxt not in seen:
                visit(*nxt, seen | {nxt}, updated, start)

    for start_grade in states[0]:
        start = (0, start_grade)
        visit(*start, {start}, [0, 0, 0], start)
    return found


def full_cycle_works(q, params):
    """A cycle of three trips fixes all three grade sets up to translation."""
    modulus = params[0]
    arrow = steps(q, params)
    seen = set()
    for bits in product((0, 1), repeat=9):
        states = trace_word(bits, arrow, modulus)
        if states is None:
            continue
        key = tuple(tuple(sorted(s)) for s in states)
        if key in seen:
            continue
        seen.add(key)
        if balanced(simple_imbalances(states, arrow, modulus)):
            return True
    return False


def place(base, extra, modulus):
    """Translate a second cycle while keeping at most three grades per vertex."""
    required = next((i for i in range(3) if len(base[i])+len(extra[i]) > 3), None)
    shifts = ({(a-b) % modulus for a in base[required] for b in extra[required]}
              if required is not None else {0})
    for shift in shifts:
        union = [set(a) | {(y+shift) % modulus for y in b} for a, b in zip(base, extra)]
        if all(len(s) <= 3 for s in union):
            yield union


def short_cycles_work(q, params):
    modulus = params[0]
    arrow = steps(q, params)
    cycles = set()
    for t in (1, 2):
        for bits in product((0, 1), repeat=3*t):
            states = trace_word(bits, arrow, modulus)
            if states is None:
                continue
            canonical = min(tuple(tuple(sorted((w-y) % modulus for w in s)) for s in states)
                            for y in states[0])
            cycles.add((word_counts(bits), canonical))
    for triple in combinations(cycles, 3):
        if not positive_three(*(p for p, cycle in triple)):
            continue
        a, b, c = sorted((s for p, s in triple), key=lambda s: len(s[0]), reverse=True)
        if len(b[0]) == 1:
            continue  # With at most one two-trip cycle, the primitive degree is at most 6.
        for union in place(a, b, modulus):
            if any(place(union, c, modulus)):
                return True
    return False


def formal_words(t):
    """Positions as integer coefficients of (delta,u,v), before choosing phases."""
    for bits in product((0, 1), repeat=3*t):
        pos = [[], [], []]
        coeff = [0, 0, 0]
        for i, bit in enumerate(bits):
            axis = i % 3
            pos[axis].append(tuple(coeff))
            if axis < 2:
                coeff[axis+1] += bit
            else:
                coeff[0] += 1
                coeff[1] -= bit
                coeff[2] -= bit
        yield word_counts(bits), pos


def pair_fits(first, second, delta, w, m, n, r, s):
    """For u=m*w+s*theta, v=n*w-r*theta, test all possible circle phases theta."""
    def affine(coeff):
        t, x, y = coeff
        return (t*delta+(m*x+n*y)*w) % 1, s*x-r*y

    candidates = []
    for large, small in zip(first, second):
        for state in small:
            h, c = affine(state)
            roots = set()
            for other in large:
                g, d = affine(other)
                rhs = (g-h) % 1
                slope = c-d
                if slope:
                    roots.update(((rhs+k)/slope) % 1 for k in range(abs(slope)))
                elif rhs == 0:
                    break  # This required inclusion holds for every theta.
            else:
                if not roots:
                    return False
                candidates.append(roots)
    return not candidates or bool(set.intersection(*candidates))


def check_collinear():
    candidates = set()
    classes = cycle_classes()
    for (t, a), (s, b) in combinations(classes, 2):
        if determinant(a, b) or sum(x*y for x, y in zip(a, b)) >= 0:
            continue
        k, l = gcd(*a), gcd(*b)
        degree = (t*l+s*k) // gcd(k, l)
        for q in range(10, degree+1):
            if degree % q == 0:
                candidates.add((q, min(t, s), max(t, s)))
    assert candidates == {(12, 2, 3), (12, 3, 3), (15, 3, 3)}
    counts = Counter()
    words = {t: list(formal_words(t)) for t in (2, 3)}
    for q, t, _ in sorted(candidates):
        delta = Fraction(1, q)
        for a, first in words[3]:
            for b, second in words[t]:
                if determinant(a, b) or sum(x*y for x, y in zip(a, b)) >= 0:
                    continue
                k, l = gcd(*a), gcd(*b)
                if ((3*l+t*k) // gcd(k, l)) % q:
                    continue
                r, s = (x//k for x in a)
                m, n = next((m, n) for m, n in product(range(-3, 4), repeat=2) if m*r+n*s == 1)
                for j in range(k):
                    w = (-3*delta+j)/k
                    if (l*w-t*delta) % 1:
                        continue
                    counts[q] += 1
                    assert not pair_fits(first, second, delta, w, m, n, r, s)
    assert counts == {12: 474, 15: 144}
    return counts


def ninths_example():
    states = [{0, 2, 7}, {1, 3, 7}, {1, 3, 6}]
    offsets = [(0, 1), (0, 3), (1, -3)]
    totals = [0, 0, 0]
    degree = 0
    trace_valuation = 0
    for word, weight in [('100101', 2), ('110010', 1), ('011', 3)]:
        bits = list(map(int, word))
        values = []
        for start in states[0]:
            current = start
            value = 0
            for i, bit in enumerate(bits):
                axis = i % 3
                offset = offsets[axis][bit]
                nxt = (current+offset) % 9
                if nxt not in states[(axis+1) % 3]:
                    break
                value += (nxt-current-offset) // 9
                current = nxt
            else:
                if current == start:
                    values.append(value)
        assert len(values) == 1
        trace_valuation += weight*values[0]
        degree += weight*(len(bits)//3)
        for i in range(3):
            totals[i] += weight*sum(bits[i::3])
    assert (degree, trace_valuation, totals) == (9, -1, [5, 5, 5])


def main():
    phases, short_orders = possible_phases()
    assert short_orders == {10, 12, 14, 18}
    assert sum(map(len, phases.values())) == 3372
    for q, assignments in phases.items():
        for params in assignments:
            assert not full_cycle_works(q, params)
            if q in short_orders:
                assert not short_cycles_work(q, params)
    counts = check_collinear()
    ninths_example()
    print('3372 phase assignments checked against all full-cycle configurations')
    print('Short-cycle triples excluded at orders', sorted(short_orders))
    print('Collinear word-pair tests:', dict(counts))
    print('Order-nine example: balanced degree 9, invariant valuation -1')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without Python optimization so checks execute.')
    main()
