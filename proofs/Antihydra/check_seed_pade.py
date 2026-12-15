"""Exact integer and Fraction checks for SeedPade.md. No nonstandard packages."""
from fractions import Fraction as F
from math import comb, gcd

# c, d, 10^4 L_1, h_0, 1000 alpha, 1000 sigma
ROWS = [(25,17,15540,582,4434,60), (3,2,15395,138,4352,111),
        (8,5,15407,53,4135,297), (5,3,15454,86,4013,412),
        (7,4,16219,60,3916,579), (9,5,16636,79,3862,669),
        (2,1,19377,150,3725,1021)]


def constants(c, d, g, h0, alpha, sigma):
    om = F((c+d)**(c+d), d**(2*d)*(c-d)**(c-d))
    for is_error in [False, True]:
        def deriv(x):
            if is_error:
                return d*(1-x)*(9-x)-d*x*(9-x)-(c-d)*x*(1-x)
            return (c-d)*(1-x)*(9-8*x)-d*x*(9-8*x)-8*d*x*(1-x)
        lo, hi = F(0), F(1)
        for _ in range(30):
            x = (lo+hi)/2
            if deriv(x) > 0:
                lo = x
            else:
                hi = x
        assert deriv(lo) >= 0 >= deriv(hi)
        if is_error:
            val = hi**d*(1-lo)**d*(1-lo/9)**(c-d)
            base = om*val / (F(g,10000)**d*9**d*8**c)
            t = alpha
        else:
            val = hi**(c-d)*(1-lo)**d*(1-8*lo/9)**d
            base = om*val / (F(g,10000)**d*9**(c-d))
            t = sigma
        assert base**1000*2**(c*t) < 1


def approximant(c,d,h,delta):
    m, n = c*h, d*h-delta
    q = [comb(2*n-r,n)*comb(m-n-1+r,r) for r in range(n+1)]
    G = gcd(*q)
    p = [(-1)**(n+r)*comb(m+n,r)*comb(2*n-r,n) for r in range(n+1)]
    # From Q's sign and P(0)=Q(0).
    P = sum(x*9**(n-r) for r,x in enumerate(p))
    Q = (-1)**n*sum(x*9**(n-r) for r,x in enumerate(q))
    assert P % G == Q % G == 0
    E = 9**m*P-8**m*Q
    assert E > 0 and E % G == 0
    return P//G, Q//G, E//G


def application():
    assert 3**200 < 2**317
    assert 256**2000*14600**2000 < 2**(3*14600)
    assert F(4434,1000) > F(585,1000)*F(2000,267)+F(317,200*32)+F(3,2000)
    assert F(60,1000) > F(317,200*32)+F(3,2000)
    assert F(2801,2000)*110000+150 < 156000
    y = 7
    b = 0
    for _ in range(156000):
        b += 3*(y%2)-1
        y = (3*y+1)//2
        assert b >= 0
    return b


if __name__ == '__main__':
    for row in ROWS:
        constants(*row)
        for delta in (0,1):
            for h in (2,4,10):
                P,Q,E = approximant(*row[:2],h,delta)
                assert (-1)**delta*Q > 0
    print("Padé exponents, sample identities and inequalities passed.")
    print("Minimum credit including the start = 0. Credit at 156000 =", application())
