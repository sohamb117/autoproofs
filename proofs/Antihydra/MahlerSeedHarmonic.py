"""Emit 2,048 rigorously rounded upper bounds for the b=13/10 seed harmonic."""

from fractions import Fraction as Q
from math import ceil, floor


def upper_bound(word):
    b = Q(13, 10)
    left = Q(2*(word & 1), 3) + sum(
        Q((word >> j) & 1, 9)*Q(2, 3)**(j-1) for j in range(1, 11))
    right = left + Q(2, 3)**10/3
    quadrant = floor(2*(left+right)+Q(1, 2))
    a, z = 2*left-Q(quadrant, 2), 2*right-Q(quadrant, 2)
    lo = min(Q(31415, 10000)*a, Q(31416, 10000)*a)
    hi = max(Q(31415, 10000)*z, Q(31416, 10000)*z)
    assert -1 <= lo <= hi <= 1
    radius, distance = max(-lo, hi), max(lo, -hi, 0)
    error = 5*radius**4/96
    cos_lo, cos_hi = 1-radius**2/2, 1-distance**2/2+error
    sin_lo, sin_hi = lo-lo**3/6-error, hi-hi**3/6+error
    return [cos_hi+b*sin_hi, b*cos_hi-sin_lo, -cos_lo-b*sin_lo,
            sin_hi-b*cos_lo, cos_hi+b*sin_hi][quadrant]



def check_executable(executable, exponent, table):
    """Cross-check a short run against the direct, one-step integer recurrence."""
    from subprocess import run
    limit = 2**exponent
    h, digits = 8, bytearray()
    for _ in range(limit+10):
        digits.append(1-h%2)
        h = 3*h//2
    word = sum(bit << j for j, bit in enumerate(digits[:11]))
    evens = total = min_credit = last_bad = 0
    caps = [4800, 4900, 5000, 5100]
    last_above = [0]*len(caps)
    for n in range(1, limit+1):
        evens += digits[n-1]
        total += table[word]
        min_credit = min(min_credit, 3*evens-n)
        if total > 5390*n-22520:
            last_bad = n
        for j, cap in enumerate(caps):
            if total > cap*n:
                last_above[j] = n
        if n < limit:
            word = word//2 + (digits[n+10] << 10)
    expected = [limit, evens, min_credit, total, last_bad]+last_above
    actual = run([executable, str(exponent)], input='\n'.join(map(str, table))+'\n',
                 text=True, capture_output=True, check=True)
    values = [int(line.rsplit(' ', 1)[-1]) for line in actual.stdout.splitlines()]
    assert values == expected, (expected, values)
    print(f"All {len(values)} totals agree through {limit} direct recurrence steps.")


if __name__ == '__main__':
    from argparse import ArgumentParser
    parser = ArgumentParser()
    parser.add_argument('--check-executable', metavar='BINARY')
    parser.add_argument('--exponent', type=int, default=16, choices=range(3, 21))
    args = parser.parse_args()
    table = [ceil(10000*upper_bound(word)) for word in range(2048)]
    if args.check_executable:
        check_executable(args.check_executable, args.exponent, table)
    else:
        print(*table, sep='\n')
