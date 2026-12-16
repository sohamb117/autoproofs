"""Outward-rounded partial integrals, using integer arithmetic only."""
from math import isqrt
from check_harmonic import orbit
from functools import lru_cache
S = 10**18

@lru_cache(None)
def bounds(b):
    # beta^(-b/2) / 3
    if b >= 256:
        assert S*S*2**256 < 9*3**256
        return 0, 1
    n,d = (2**b,3**b) if b>=0 else (3**(-b),2**(-b))
    lower = isqrt(S*S*n//(9*d))
    return lower, lower+1

def check(seed,N):
    e=lo=hi=0
    first=None
    lowest=0
    for i,w in enumerate(orbit(seed,N)[1]):
        b=3*e-i
        if w:
            lowest=min(lowest,b)
            l,h=bounds(b)
            lo+=l
            hi+=h
            e+=1
        if 3*e<i+1 and first is None:
            first=i+1
        if i+1 in (9,10,16,100,1000,N):
            print(seed,i+1,e,first,lowest,lo,hi,'units of 1e-18')
    return first,lowest,lo,hi

if __name__=='__main__':
    f,m,l,h=check(7,10**6)
    assert f is None and m==0 and 12606820473*S<10**10*l<h*10**10<12606820474*S
    f,m,l,h=check(21,16)
    assert f==4 and m==-3 and l>2*S
