"""Exhaustive small tests of the one-prime version, using integer labels."""
from random import Random
from math import isqrt

def good(u,g,n):
    v=u+g
    for _ in range(n):
        if u%2>v%2:return False
        u,v=(3*u+1)//2,(3*v+1)//2
    return True

def word(g,n):
    out=''
    for _ in range(n):
        out+=str(g%2)
        g=(3*g+1)//2
    return out

def trial(n,seed):
    m=2**n
    k=(n-1)//3
    Q=2**(2*k+2)
    # Use a small prime here to exercise the modular zero convention.
    p=10*m+1
    while any(p%i==0 for i in range(2,isqrt(p)+1)): p+=2
    rng=Random(seed)
    shifts=[rng.randrange(p) for _ in range(2*k+2)]
    labels=[sum((pow((r+v)%p,(p-1)//2,p)==p-1)<<j for j,r in enumerate(shifts)) for v in range(2*m)]
    low,high=Q,0
    for g in range(1,m+1):
        A=[u for u in range(m) if good(u,g,n)]
        w=word(g,n)
        assert len(A)==2**(n-w.count('1'))
        h=len({labels[u]^labels[u+g]^labels[0]^labels[g] for u in A})
        if w.count('1')<=k:low=min(low,h)
        else: high=max(high,h)
    print(n,p,Q,high,low,high/Q,low/Q)
    assert high<=Q/4 and low>0.30*Q

def critical(n):
    k=(n-1)//3
    p=100003
    rng=Random(721)
    shifts=[rng.randrange(p) for _ in range(2*k+2)]
    def label(v):
        return sum((pow((r+v)%p,(p-1)//2,p)==p-1)<<j for j,r in enumerate(shifts))
    for last in '01':
        target='1'*k+'0'*(2*k)+last
        g=next(i for i in range(7,7*(2**n)+1,14) if word(i,n)==target)
        A=[u for u in range(2**n) if good(u,g,n)]
        assert len(A)==2**(n-k-int(last))
        h=len({label(u)^label(u+g) for u in A})
        print(g,target,len(A),h)
        assert (h>0.30*2**(2*k+2))==(last=="0")
if __name__=='__main__':
    for n in (7,10):trial(n,721)
    critical(13)
