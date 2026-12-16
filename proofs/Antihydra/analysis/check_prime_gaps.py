"""Small checks of four-prime differences, the dilation identity and adjacent gaps."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import log,isqrt,prod
import numpy as np

def primes(n):
    a=bytearray([1])*(n+1)
    a[:2]=b'\0\0'
    for i in range(2,isqrt(n)+1):
        if a[i]: a[i*i::i]=bytes((n-i*i)//i+1)
    return [i for i,v in enumerate(a) if v]

def local(p,t):
    return 1+F(p-1 if t%p==0 else -1,(p-1)**4)
for p in (2,3,5,7,11,13):
    freq=Counter((a+b-c-d)%p for a,b,c,d in product(range(1,p),repeat=4))
    for t in range(p):
        assert F(p*freq[t],(p-1)**4)==local(p,t)
d=7; marks=0
for i in range(10000):
    w=d%2
    marks+=w
    y=(3*d+w)//2
    for p in (2,3,5,7,11,13,17,19,23):
        assert local(p,6*y)/local(p,2*y)==(F(6,5) if p==3 and w else 1)
        assert local(p,6*(y+1))/local(p,2*(y+1))==(F(6,5) if p==3 and not w else 1)
        assert local(p,6*d)==local(p,4*y-2*w)
    d=y
print("10000 inputs, marks",marks)

def counts(X):
    a=np.zeros(X)
    ps=[p for p in primes(2*X) if p>X]
    for p in ps:a[p-X-1]=log(p)
    P=np.fft.rfft(a,n=4*X)
    c=np.fft.irfft(abs(P)**4,n=4*X)[:2*X]/((2*X**3+X)/3)
    if X<=128:
        direct=np.zeros(2*X)
        for a,b,x,y in product(ps,repeat=4):
            if (t:=a+b-x-y)>=0:
                direct[t]+=prod(map(log,(a,b,x,y)))
        assert np.max(abs(direct/((2*X**3+X)/3)-c))<1e-10
    return c

counts(64);counts(128)
for X in (2**15,2**17,2**19):
    c=counts(X)
    d=7; E=0;S=0.
    for i in range(12):
        E+=d%2
        d=(3*d+d%2)//2
        S+=5*(c[6*d]/c[2*d]-1)
    print("X",X,"12-step count",E,"prime estimate",float(S))
