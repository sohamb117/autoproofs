"""Finite arithmetic checks for the surface argument. No Vojta test."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd

def val(x,p):
    assert x
    n,d=abs(x.numerator),x.denominator
    z=0
    while n%p==0:n//=p;z+=1
    while d%p==0:d//=p;z-=1
    return z

def strip(x):
    for p in (2,3):
        while x%p==0:x//=p
    return x

a=F(2,3)
count=0
for seed in (7,21,19215,47887):
    d=[seed]
    for _ in range(44): d.append((3*d[-1]+1)//2)
    U=[x*a**i for i,x in enumerate(d)]
    for i,j,N in combinations(range(1,45),3):
        if not d[i]%2 or not d[j]%2: continue
        B=U[j]-U[i]; C=U[N]-U[j]
        assert val(B,2)==i and val(C,2)==j
        assert a**i/3<=B<=a**i and a**j/3<=C<=a**j
        J,K=-val(B,3),-val(C,3)
        assert i<J<=j<K<=N
        for s,k in ((2,1),(5,3),(3,1)):
            W=C**k/B**s
            assert val(W,2)==k*j-s*i and val(W,3)==s*J-k*K
            D=strip(W.denominator)
            assert strip(B.numerator)**s%D==0
            if k*j>=s*i:
                assert 3**(s*J)<=3**(k*K+s)*D
        count+=1
print('orbit triples',count)
# At a denominator root c=1 of multiplicity m, test C=B^s/(X-1)^m.
trials=0
for p in (5,7,11,13,101):
    for m in (1,2,5,12,37):
        for s in (2,3,7):
            for e in range(1,20):
                for f in range(1,12):
                    if s*e<m*f:continue
                    X=1+p**f; B=p**e
                    C=F(B**s,(X-1)**m)
                    assert val(C,p)>=0
                    loss=-val(C/B**s,p)
                    assert s*(val(B,p)+val(X-1,p)-1)>=loss
                    trials+=1
print('denominator contacts',trials)
# Irreducible cover C^3=B^5(1+X), normalized residual T^3-1.
for h in range(3,15):
    B=2**(3*h); u=1+2**(3*h); X=u**3-1; C=2**(5*h)*u
    assert C**3==B**5*(1+X)
    assert val(X,2)==val(B,2) and val(C,2)*3==5*val(B,2)
    assert val(1+F(B**5,3*C**2),2)==0
print('cover checks',12)
