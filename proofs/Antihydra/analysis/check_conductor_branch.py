"""Run with numpy. Exact counts, primitive support, rational identities and tail bounds."""
from collections import Counter
from fractions import Fraction as F
from math import comb
import numpy as np
from forest_trace import forest, character_table_transform

def trees(h,l):
    if h==0: return int(l==0)
    if l<h or (l-h)%3: return 0
    return h*comb(l,(l-h)//3)//l

def state(d,j):
    if d%32!=7: return 0,0
    h=1
    for i in range(j):
        if h==0: return 0,0
        b=d%2
        if i==j-1: return 1-2*b,h
        h+=3*b-1
        d=(3*d+b)//2

A={n:[r for r in forest(n-4) if r%32==7] for n in range(13,26,3)}
checks=0
for j in range(6,17):
    q=1<<j
    f=np.zeros(q)
    for n,words in A.items():
        if n<j: continue
        count=Counter(r%q for r in words)
        for d in range(7,q,32):
            s,h=state(d,j)
            f[d]=s
            assert count[d]-count[d^(q//2)] == (s*(trees(h-1,n-j)-trees(h+2,n-j)) if s else 0)
            checks+=1
    p=np.array([pow(5,k,q) for k in range(q//4)])
    r=np.stack([p,q-p])
    c=character_table_transform(f[r],False)/(q//2)
    assert np.max(abs(c[:,::2]))<1e-13
    assert np.max(abs(character_table_transform(c,True)-f[r]))<1e-12
    for u in (F(1,2),F(4,5),F(1),F(3,2)):
        z=2*u/(1+u**3)
        for d in (7,39,71,A[13][0],A[16][-1]):
            val=z**5*u**8
            for k in range(6,j+1):
                s,h=state(d,k)
                if s: val+=z**k*(1-u**3)*s*u**(h-1)/2
            x,H=d,1
            for k in range(1,j+1):
                H+=3*(x%2)-1
                x=(3*x+1)//2
                if not H: break
            assert val==z**k*u**H
print('forest sizes',list(map(len,A.values())),'count checks',checks)
for j in range(6,201):
    T=16*j*j
    assert 96*j*2**j*(1+T*T)*F(3*j,T)**(2*j)<F(1,2**j)
print('primitive support, reconstruction, telescoping, tail margins passed')
