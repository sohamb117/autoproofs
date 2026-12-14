"""Small exact tests for MatrixScaleBound.md, using only the standard library."""
from collections import Counter
from itertools import permutations, product
from math import comb, prod


def sign(perm):
    return (-1) ** sum(v > w for i, v in enumerate(perm) for w in perm[i+1:])


def det(columns):
    n = len(columns)
    assert all(len(c) == n for c in columns)
    return sum(sign(p)*prod(c[i] for i, c in zip(p, columns))
               for p in permutations(range(n)))


def compositions(r, n):
    if n == 1:
        yield (r,)
        return
    for i in range(r+1):
        for tail in compositions(r-i, n-1):
            yield (i,)+tail


def expand(exponents, d, rows):
    """Expand the modified basis element back into ordinary monomials."""
    a = len(rows)
    diag = [i*a+j for j, i in enumerate(rows)]
    q = min(exponents[i] for i in diag)
    pol = {tuple(b-q*(i in diag) for i, b in enumerate(exponents)): 1}
    for _ in range(q):
        nxt = Counter()
        for p in permutations(range(a)):
            for e, coeff in pol.items():
                new = list(e)
                for i, j in zip(rows, p):
                    new[i*a+j] += 1
                nxt[tuple(new)] += coeff*sign(p)
        pol = nxt
    assert pol[exponents] == 1
    for e, coeff in pol.items():
        if not coeff or e == exponents:
            continue
        assert sum(e[i] for i in diag) < sum(exponents[i] for i in diag)
        for i in range(d):
            assert sum(e[i*a:i*a+a]) == sum(exponents[i*a:i*a+a])
    return q


def test_basis():
    for d, rows, r in [(3, (2, 0), 9), (4, (2, 0, 3), 6), (3, (1,), 5)]:
        a = len(rows)
        count = Counter(expand(e, d, rows) for e in compositions(r, d*a))
        for t in range(r//a+1):
            assert sum(val for i, val in count.items() if i >= t) == comb(
                r-a*t+d*a-1, d*a-1)


def test_lines():
    # Use genuine scaled orbit vectors. Extend them by independent columns
    # to test the incidence calculation for different possible subspaces.
    for n in [7, 8, 9]:
        y = 7
        for _ in range(n):
            y = (3*y+1)//2
        x = [3**(n+1)*y]
        for s in range(n):
            if y % 2:
                x.append(2**s*3**(n-s))
            y = (3*y+1)//2
        assert sum(x) % 2**n == 0
        d = len(x)
        unit = [tuple(int(i == j) for i in range(d)) for j in range(d)]
        grid = list(product(range(1, 4), repeat=d))
        for a in range(1, min(d, 3)):
            z = [x] + unit[1:d-a]
            good = 0
            for tail in ([[]] if a == 1 else [[w] for w in grid]):
                coeff = [det(z+[e]+tail) for e in unit]
                assert sum(t*c for t, c in zip(x, coeff)) == 0
                if not coeff[0]:
                    continue
                mx = max(map(abs, coeff))
                for v in grid:
                    val = sum(t*c for t, c in zip(v, coeff))
                    if 3*abs(val) < mx:
                        continue
                    good += 1
                    line_point = [coeff[0]*t-val*e for t, e in zip(v, unit[0])]
                    assert sum(t*c for t, c in zip(line_point, coeff)) == 0
                    assert 3*d*abs(val)*max(x[1:]) >= x[0]*abs(coeff[0])
            assert good


if __name__ == '__main__':
    test_basis()
    test_lines()
    print('Exact basis, diagonal-count and line-incidence tests passed.')
