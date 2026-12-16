"""Exact small counts and rational entropy margins for stride_windows.md."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from check_projection import H

assert 3**200<2**317
assert F('1.585')*H(F('.1584'))<F('.9993')
assert F('.9998')+F('1.585')*F('.1584')>F('1.25')
for p,l,h in [('.056','.9994','1.2'),('.096','1.2','1.4'),('.124','1.4','1.586')]:
    assert (F(h)-F('.9994'))<3*F(h)*F(p)
    assert F(l)*(1-H(F(p)))>F('.62')

def T(x,n):
    for i in range(n):
        x=(3*x+1)//2
    return x

def order(x):
    return (x&-x).bit_length()-1

def verify(d,s,l):
    D=2**d
    M=2**(s+l)
    N=D*M
    Y=[T(i,s)%2**l for i in range(M)]
    B={(i-j)%M for i in range(M) for j in range(M) if Y[i]==Y[j]}
    assert len(B)<=4*3**s
    # Count witnesses by solving (2) once, then distributing to all odd lifts.
    P=[sum(t*2**i*3**(d-1-i) for i,t in enumerate(w)) for w in product((0,1),repeat=d)]
    C=Counter({a:D for a in range(1,N,2)})
    for p,q in product(P,repeat=2):
        if p==q:continue
        j=order(p-q)
        R=N>>j
        for v in range(-D+2**j,D,2**(j+1)):
            assert order(v)==j
            inv=pow(3**d*(v>>j),-1,R)
            for b in B:
                a=(((D*b-p+q)>>j)*inv)%R
                assert a%2
                for lift in range(a,N,R): C[lift]+=1
    assert sum(C.values())*2<=N*(D+8*D**2*F(3,2)**s/2**l)
    values=[T(i,d+s)%2**l for i in range(N)]
    for a in C:
        for u in (range(N) if N<=128 else (0,1,7,N-1,N//2)):
            freq=Counter(values[(u+a*z)%N] for z in range(D))
            assert sum(v*v for v in freq.values())<=C[a]
    return len(C)*(N if N<=128 else 5)

print('rational margins passed, origin-step tests:',sum(verify(d,s,l) for d in range(1,5)
      for s,l in [(0,d),(d,(317*d+199)//200)]))
