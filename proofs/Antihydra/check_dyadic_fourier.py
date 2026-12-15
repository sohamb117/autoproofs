"""Small exact checks for DyadicFourierSummability.md with Python 3.9+."""
from fractions import Fraction
from itertools import product
from math import comb
from check_first_passage_fourier import forests, count, run


def residue(word):
    m = 1 << len(word)
    return sum((b << i)*pow(3, -i-1, m) for i, b in enumerate(word)) % m


def center(x, m):
    return (x+m//2) % m - m//2


def check_phase():
    for H in range(1, 13):
        for L in (H, H+2):
            m = 1 << L
            seen = set()
            for odd in range(1, 1 << H, 2):
                h = odd << (L-H)
                M = [0]
                for j in range(1, H+1):
                    i = H-j
                    x = center(h * (1 << i) * pow(3, -i-2, m), m)
                    assert x % (1 << (L-j)) == 0
                    M.append(x >> (L-j))
                    assert M[-1] % 2 == 1
                assert M[1] == -1 and tuple(M) not in seen
                seen.add(tuple(M))
                for n in range(1, H//4+1):
                    check = M[4*n]
                    for i in range(n, 4*n):
                        e, rem = divmod(M[i+1]-3*M[i], 1 << i)
                        assert not rem and abs(e) <= 2
                        check -= e * (1 << i) * 3**(4*n-1-i)
                    assert check == 3**(3*n)*M[n]
            assert len(seen) == 1 << (H-1)


def check_shorten():
    for m in range(2, 7):
        L = 3*m+1
        modulus = 1 << L
        for w in forests(1, m):
            assert w[0] == 1
            z = (-7-residue(w)) % modulus
            assert z % 2 == 0
            assert z//2 == (-11-residue(w[1:]))*pow(3,-1,modulus//2) % (modulus//2)
            assert run(8+z, L)[2] == L
    for s in range(2, 8):
        for m in range(1, 5):
            L = 3*m+s
            occ = sum(w[:3] in ((1,0,0),(0,1,0)) for w in forests(s,m))
            assert occ == 2*count(s,m-1)
            assert Fraction(occ,count(s,m)) == Fraction(
                2*m*(L-m)*(L-m-1), (L-1)*(L-2)*(L-3))


def weighted(s, m, t):
    return sum(comb(t, j)*Fraction(-1, 32)**j*count(s,m-2*j) for j in range(t+1))


def check_marks():
    for s,m in product((2, 3, 11, 36), (12, 24, 36, 72, 144)):
        L = 3*m+s
        for t in range(1, m//12+1):
            g = sum(comb(t,j)*Fraction(-1,32)**j*comb(L-1-6*j,m-1-2*j)
                    for j in range(t+1))
            b = weighted(s,m,t)
            assert s*g == m*b + Fraction(t,16)*weighted(s,m-2,t-1)
            assert 0 <= b/count(s,m) <= g/comb(L-1,m-1) <= (
                1-Fraction(m*m,2048*L*L))**t


def check_bisection():
    for H in range(1, 2049):
        blocks = {}
        rem = H
        while rem >= 2:
            l = 1 << (rem.bit_length()-2)
            blocks.setdefault(l, []).append(H-rem)
            assert len(blocks[l]) <= 2
            rem -= l
        for j in reversed(range(H.bit_length()-1)):
            l = 1 << j
            starts = sorted(blocks[l])
            assert starts[-1]+2*l <= H
            assert all(x+l <= y for x,y in zip(starts, starts[1:]))
            if j:
                blocks.setdefault(l//2, []).extend(a for x in starts for a in (x,x+l//2))


if __name__ == "__main__":
    check_phase()
    check_shorten()
    check_marks()
    check_bisection()
    print("Phase, congruence, seed, swap and lookahead checks passed.")
