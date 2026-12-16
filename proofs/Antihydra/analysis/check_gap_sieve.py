"""Exact small sieve experiments. No prime asymptotics used."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt,log,pi

def primes(x):
    a=bytearray([1])*(2*x+1)
    for i in range(2,isqrt(2*x)+1):
        if a[i]:
            for j in range(i*i,2*x+1,i):a[j]=0
    return [p for p in range(x+1,2*x+1) if a[p]]

def good(u,v,n):
    for _ in range(n):
        if u%2<v%2:return False
        u,v=(3*u+1)//2,(3*v+1)//2
    return True

def odd_count(d,n):
    s=0
    for _ in range(n):
        s+=d%2
        d=(3*d+1)//2
    return s

def test(n,d,P):
    q=2**n
    U=[u for u in range(64*q,65*q) if good(u,u-d,n)]
    assert len(U)==2**(n-odd_count(d,n))
    t=2*((n-1)//3)+2
    universe=(1<<len(U))-1
    masks=Counter(sum((pow(u*(u-d),(p-1)//2,p)==1)<<i
                      for i,u in enumerate(U)) for p in P)
    dist={universe:1}
    for _ in range(t):
        new=Counter()
        for m,w in masks.items():
            for a,b in dist.items(): new[a&m]+=w*b
        dist=new
    prob=1-F(dist.get(0,0),len(P)**t)
    print(n,d,len(U),float(prob))
    if 3*odd_count(d,n)<n:assert prob>F(33,100)
    else:assert prob<F(26,100)

# Check all products for gap seven up to N=14 by sieving square factors
# separately on the two adjacent intervals.
def kernels(a,b):
    v=list(range(a,b))
    for p in range(2,isqrt(b)+1):
        r=p*p
        for j in range((-a)%r,b-a,r):
            while v[j]%r==0:v[j]//=r
    return v

from math import gcd
for n in range(1,15):
    q=2**n
    k=kernels(64*q-7,65*q)
    D={a*b//gcd(a,b)**2 for a,b in zip(k,k[7:])}
    assert len(D)==q and 1 not in D
P=primes(100000)
for n,d in [(4,7),(4,21),(7,7)]:
    test(n,d,P)
N=10**6
L=log(N)
# endpoint errors per polynomial, in units sqrt(Y)*N*log N
assert 4*(11/(2*pi)+2/L)+2*(121*L/(8*pi)+2/L)/N+22/N+8/L<20
assert 1000*L/N**4<N**-3
assert 1+4/N**2<1.001
