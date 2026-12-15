"""Exact rational certificate for the two trigonometric polynomial inequalities."""

from fractions import Fraction as Q
from math import comb

LOW = 2*Q(314159, 100000)/3
HIGH = 2*Q(314160, 100000)/3


def branch_coefficients():
    """Taylor minorants of R_+(t)/t and R_-(t), for 0 <= t <= 1."""
    a, b = LOW, HIGH
    plus = [3*a/4-Q(3, 2), Q(5, 2)-b*b/2, -b**3/8,
            a**4/24, a**5/160, -b**6/720, -b**7/6720]
    minus = [Q(3, 2), -3*b/4-Q(3, 2), Q(5, 2)-b*b/2, a**3/8,
             a**4/24, -b**5/160, -b**6/720]
    return plus, minus


def bernstein(coeff, left, right):
    """Bernstein coefficients after the change x = left + (right-left)u."""
    d = len(coeff)-1
    power = [sum(coeff[k]*comb(k,j)*left**(k-j)*(right-left)**j
                 for k in range(j,d+1)) for j in range(d+1)]
    return [sum(power[j]*Q(comb(k,j),comb(d,j)) for j in range(k+1))
            for k in range(d+1)]


if __name__ == "__main__":
    for coeff, target in zip(branch_coefficients(), [Q(33, 1000), Q(24, 1000)]):
        minimum = min(min(bernstein(coeff, Q(i,8), Q(i+1,8))) for i in range(8))
        print(minimum, float(minimum))
        assert minimum > target
