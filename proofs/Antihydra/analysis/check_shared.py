"""Exact tests of shared digits with rational upper cost 0.585."""
from itertools import product
from random import Random
from fractions import Fraction as F
from collections import Counter
from math import gcd

def val(x,p):
    assert x
    v=0
    while x%p==0:
        x//=p
        v+=1
    return v

stats=Counter()
def test(w,L):
    J=max(i for i,x in enumerate(w) if x)
    cost=[585+1000*x for x in w]
    D=[2**i*3**(J+3-i) for i in range(J+4)]
    start=0
    chunks=[]
    while start<=J:
        while not w[start]:start+=1
        u=start; T=cost[u]
        while T<2*L-4755 and u<J:
            u+=1;T+=cost[u]
        r=u
        while not w[r]:r-=1
        chunks.append((start,r,sum(cost[start:r+1])))
        start=u+1
    previous=set()
    total=0
    for s,r,T in chunks:
        S=sum(D[j]*w[j] for j in range(s,r+1))
        assert val(S,2)==s
        total+=S
        if T>=L-2755:
            i=s; c=cost[i]
            while 2*c<T:
                i+=1;c+=cost[i]
            assert s+3<=i<r
            stats['pivot '+str(w[i])]+=1
            targets=range(3)
        else:
            i=r+3; targets=range(1,4)
            stats['short internal' if r<J else 'short last']+=1
        here=set()
        for t in targets:
            left={j:w[j] for j in range(s,min(r+1,i))}
            right={j:w[j] for j in range(i+1,r+1)}
            z=i if t!=3 else i-1
            left[z]=(w[i] if i<=r else 0)-(t if t!=3 else 2)
            right[z]=t if t!=3 else 2
            x,y=[sum(D[j]*v for j,v in m.items()) for m in (left,right)]
            assert x+y==S and min(x,y)>0 and val(y,2)>=s+3
            for m,num in ((left,x),(right,y)):
                p=min(j for j in m if m[j])
                q=max(j for j in m if m[j])
                row=[m.get(j,0) for j in range(p,q+1)]
                assert all(v in (0,1) for v in row[1:-1])
                assert (q-p+1)*585+1000*sum(v!=0 for v in row)<L
                assert val(num,3)==J+3-q
                assert val(num,3) not in previous
                here.add(val(num,3))
                C=num//(2**p*3**(J+3-q))
                assert C<3**len(row)*(2 if row[0]==2 else 1)
        previous.update(here)
    assert total==sum(d*b for d,b in zip(D,w))
    assert len(chunks)<=sum(cost)//(2*L-4755)+1
    stats['words']+=1

rng=Random(48)
for i in range(250):
    w=[1]+[rng.randrange(3)==0 for _ in range(180)]+[0]*3
    for L in [12300,17528,28000]:test(w,L)
for i in (1,2,4,6,15,33,60):
    test(([1]+[0]*i)*10+[0]*3,12300)
for w in product(range(2),repeat=12):
    test([1]+list(w)+[0]*3,12300)
d=7
bits=[]
for i in range(500):
    bits.append(d%2)
    d=(3*d+d%2)//2
for L in [12300,17528,28000]:test(bits+[0]*3,L)
print(stats)
