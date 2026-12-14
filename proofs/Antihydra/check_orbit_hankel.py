"""Exact sanity checks for OrbitHankel.md. Python 3, no dependencies."""
from itertools import product


def conditions(m, d, h):
    return (2**(m+d) > 24*h*3**d and
            7*3**m > 2**(m+d)*(d+1)*h)


def parity(n):
    y = 7
    word = []
    for _ in range(n):
        word.append(y % 2)
        y = (3*y+1)//2
    return word


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return len(pivots)


def check():
    assert 7*9**100 > 101*8**100*2**10
    assert (9*50)**10 > 2*(8*51)**10
    for d in range(100, 501):
        assert conditions(2*d, d, 2**(d//10))
    for d in range(1, 7):
        for h in (1, 2, 3):
            m = 1
            while not conditions(m, d, h):
                m += 1
            u = parity(m+d)
            images = set()
            for c in product(range(h+1), repeat=d+1):
                image = tuple(sum(x*u[i+j] for j, x in enumerate(c))
                              for i in range(m))
                assert image not in images
                images.add(image)
    for d in (100, 200, 300, 400, 500):
        u = parity(3*d)
        bits = sum(b << i for i, b in enumerate(u))
        mask = (1 << (d+1))-1
        r = binary_rank((bits >> i) & mask for i in range(2*d))
        print('d =', d, 'rank modulo two =', r, 'of', d+1)
        assert r == d+1


if __name__ == '__main__':
    check()
