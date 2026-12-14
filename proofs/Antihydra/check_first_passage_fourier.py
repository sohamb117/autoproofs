"""Small exact checks for FirstPassageFourier.md. Run with Python 3.9+."""
from fractions import Fraction
from itertools import product
from math import comb


def count(s, m):
    return s * comb(3*m+s, m) // (3*m+s)


def weighted(s, m, t):
    return sum(comb(t, j) * Fraction(-1, 4)**j * count(s, m-2*j)
               for j in range(t+1))


def forests(s, m):
    if not s:
        if m == 0:
            yield ()
        return
    for word in forests(s-1, m):
        yield (0,) + word
    if m:
        for word in forests(s+2, m-1):
            yield (1,) + word


def run(a, n):
    b = 0
    for i in range(n):
        b += 2 if a % 2 == 0 else -1
        a = 3*a//2
        if b < 0:
            return a, b, i+1
    return a, b, None


def check_words():
    for k, m in product(range(6), range(5)):
        a, b, halt = run(8, k)
        assert halt is None
        s = 1+b
        n = 3*m+s
        modulus = 1 << n
        residues = set()
        t = m//2
        total = 0
        for w in forests(s, m):
            payload = sum((1 << i)*pow(3, -i-1, modulus)*bit
                          for i, bit in enumerate(w))
            z = -(a-1+payload)*pow(3, -k, modulus) % modulus
            assert run(8+(z << k), k+n)[2] == k+n
            residues.add(z)
            hits = sum(w[i:i+6] in ((1,1,0,0,0,0), (1,0,1,0,0,0))
                       for i in range(0, 6*t, 6))
            total += Fraction(7, 8)**hits
        assert len(residues) == count(s, m)
        assert total == weighted(s, m, t)
        if n <= 13:
            assert residues == {z for z in range(modulus)
                                if run(8+(z << k), k+n)[2] == k+n}


def check_counts():
    for s, m in product((1, 2, 7, 101, 1000), (12, 24, 36, 60, 120, 300)):
        n = 3*m+s
        for t in range(1, m//12+1):
            g = sum(comb(t, j)*Fraction(-1, 4)**j*comb(n-1-6*j, m-1-2*j)
                    for j in range(t+1))
            b = weighted(s, m, t)
            assert s*g == m*b + Fraction(t, 2)*weighted(s, m-2, t-1)
            assert 0 <= b/count(s, m) <= g/comb(n-1, m-1) <= (
                1-Fraction(m*m, 256*n*n))**t


def check_phases():
    for k, dmax, odd in product((0, 8, 101), (18, 72, 288, 1152), range(1, 32, 2)):
        a = 6
        marked = set()
        while 3*a <= dmax:
            for d in range(a, 3*a):
                i = dmax-d
                q = 1 << d
                r = odd*pow(3, -k-i-2, q) % q
                if 5*min(r, q-r) >= q:
                    block = set(range(i-1, i+5))
                    assert not marked & block and 0 <= i-1 and i+4 <= dmax-2
                    marked |= block
                    break
            else:
                raise AssertionError("missing phase")
            a *= 4


if __name__ == "__main__":
    check_words()
    check_counts()
    check_phases()
    print("Passed residue, forest, weighted count, and phase checks.")
