"""Exact rational verification of the equal-digit branches at the optimal slope."""

from fractions import Fraction as Q
from math import comb, factorial

PI_LO = Q(3141592653, 10**9)
PI_HI = Q(3141592654, 10**9)
BETA = Q(13, 10)


def minorant(bit):
    """Cosine through degree ten, sine through degree eleven below or nine above."""
    out = []
    for k in range(12):
        scale = (1-2*bit)*BETA if k % 2 else Q(1)
        sign = (-1)**(k//2)
        coef = scale*sign/factorial(k)
        if bit and k == 11:
            coef = Q(0)
        endpoint = PI_LO if coef >= 0 else PI_HI
        out.append(coef*(2*endpoint/3)**k)
    return out


def bernstein(coefs, left, right):
    n = len(coefs)-1
    power = [sum(coefs[k]*comb(k,j)*left**(k-j)*(right-left)**j
                 for k in range(j,n+1)) for j in range(n+1)]
    return [sum(power[j]*Q(comb(k,j),comb(n,j)) for j in range(k+1))
            for k in range(n+1)]


def equal_digit(bit):
    p = minorant(bit)
    if bit:
        p[0] += Q(13819,10000)-1
        p[1] -= Q(5874,1000)/3
        p[2] += 5
    else:
        p[0] -= 1
        p[1] -= Q(8123,1000)/3
        p[2] += Q(55,18)
        assert p[0] == 0
        p = p[1:]
    return p


if __name__ == '__main__':
    for bit in (0, 1):
        p = equal_digit(bit)
        lows = [min(bernstein(p,Q(i,12),Q(i+1,12))) for i in range(8)]
        print(f"bit {bit}, smallest coefficient {float(min(lows)):.9f}")
        assert min(lows) > 0
