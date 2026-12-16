"""Arithmetic checks on the individual orbit and on the proposed varying-prime sum."""
from math import gcd,log,isqrt,prod
from itertools import combinations

def primes(n):
    sieve=bytearray([1])*(n+1)
    sieve[:2]=bytes(2)
    for i in range(2,isqrt(n)+1):
        if sieve[i]:
            sieve[i*i::i]=bytes((n-i*i)//i+1)
    return [i for i in range(2,n+1) if sieve[i]]

def read(p,x):
    z=pow(x,(p-1)//2,p)
    return z if z!=p-1 else -1

def score(p,M,N):
    s=0
    for i,v in enumerate(M[:2*N],1):
        s+=read(p,v)
        if N<=i and 3*abs(s)>=i:return True
    return False

d=7
M=[]
for i in range(1000):
    m=3*d//2+1
    assert read(3,m)==1-2*(d%2)
    assert read(3,2*m)==-read(3,m)
    M.append(m)
    d=(3*d+1)//2
    n=i+1
    order=4*((64*n-1).bit_length())
    assert 10*128*order**2*n*(n+10)<2**order
counts=0
for i,v in enumerate(M):
    for h in range(1,min(40,i)+1):
        assert gcd(v,M[i-h])<3**h
        counts+=1
print("Legendre steps",len(M),"gcd checks",counts)
tests=failures=0
for i,v in enumerate(M):
    for s in range(3):
        for J in combinations(range(max(0,i-isqrt(16*i//25)),i),s):
            u=v*prod(M[j] for j in J)
            for a in (1,2,7,14):
                tests+=1
                failures+=isqrt(u*a)**2==u*a
print("square tests up to triples modulo 2,7",tests,"dependencies",failures)
P=primes(20000)
for n in [16,32,64,128]:
    print("N",n,"events over prime bands (count, size)",
          [(sum(score(p,M,n) for p in P if X<p<=2*X),sum(X<p<=2*X for p in P)) for X in [100,1000,10000]])
