"""Check the ratio identity with all Euler terms on the prime side. Requires numpy."""
import numpy as np
from math import comb, log
from forest_trace import character_table_transform as ft
from collections import Counter
from fractions import Fraction as F

def states(j):
    q=1<<j
    d=np.arange(q)
    h=np.ones(q,dtype=int)
    live=d%32==7
    for i in range(j-1):
        h+=3*(d%2)-1
        d=(3*d+1)//2
        live &= h>0
    return (1-2*(d%2))*live,h,live

def check(j):
    q=1<<j
    p=np.array([pow(5,i,q) for i in range(q//4)])
    units=np.stack([p,q-p])
    D,h,live=states(j)
    c=ft(D[units],False)/(q//2)
    # Arbitrary nuisance weights, since the cosets should remove them exactly.
    v=np.zeros(q)
    for d in [3,5,7,9,11,13,17,19]:
        w=1 if d==7 else log(d)
        v[d]+=w
        v[pow(d,-1,q)]-=w
    a=c*ft(v[units],True)
    # Unrestricted square-root weights. h is still updated after the first hit.
    w=(4/3)**(j-1)*np.exp2(-(h+j-2)/3)
    x=np.arange(q)
    for _ in range(j-1): x=(3*x+1)//2
    g=(1-2*(x%2))*(np.arange(q)%32==7)*np.sqrt(w)
    ac=ft(g[units],False)/(q//2)*ft(v[units],True)
    e=0
    x0=7
    prev=None
    for k in range(5,j):
        if k==5:
            e=4
            x0=59
        else:
            e+=x0%2
            x0=(3*x0+1)//2
        # A character ratio factors mod 2^k iff exponents agree mod 2^(j-k).
        m=1<<(j-k)
        packet=ac.reshape(2,-1,m).sum(axis=(0,1))
        assert abs(np.vdot(packet,packet).real-(4/3)**k*2**(-e))<1e-10
        grouped=a.reshape(2,-1,m).sum(axis=(0,1))
        energy=np.vdot(grouped,grouped).real
        scores=live.reshape(-1,1<<k).mean(axis=0)
        assert abs(energy-scores[7])<1e-10
        if prev is not None:
            dif=scores-np.tile(scores.reshape(2,-1).mean(axis=0),2)
            assert abs(energy-prev-dif[7])<1e-10
            if k%3==1:
                d=np.arange(7,1<<k,32)
                sign,height,active=states(k)
                bad=active[d]&(height[d]==1)&(sign[d]==1)
                assert np.array_equal(dif[d]<-.25,bad)
                assert np.all(abs(dif[d][height[d]>=4])<.091)
                assert max(dif[d][~bad]*-1)<.091
                assert np.all(dif[d][bad]<-.381)
                assert sum(bad)==8*comb(k-5,(k-13)//3)//(k-5) if k>=13 else sum(bad)==0
        prev=energy

for j in range(7,20): check(j)
print('All ratio levels through j=19 passed, including sibling tests and nuisance terms.')
# Exact ratio shell second moments and best possible uniform magnitude by level.
r=(5**.5-1)/2
pop=Counter({8:1})
for k in range(6,1001):
    if k%3==1:
        hits=pop[1]
        if k>=13: assert hits==8*comb(k-5,(k-13)//3)//(k-5)
        if k in [13,31,100,1000]:
            m2=sum(float(F(n,1<<(k-6)))*r**(2*(h+1)) for h,n in pop.items())
            print(k,'failure proportion',float(F(hits,1<<(k-5))),'limiting RMS',m2**.5)
    nxt=Counter()
    for h,n in pop.items():
        if h>1:nxt[h-1]+=n
        nxt[h+2]+=n
    pop=nxt
