"""Exact small-scale checks for the prime and Riesz product reductions."""
from fractions import Fraction as Q
from itertools import product
from math import log,sqrt
def seq(d,j):
    val=Q(1)
    for _ in range(j):
        val*=Q(8-2*(d%2),7)
        yield val
        d=(3*d+1)//2

def check_interval(d,n):
    # Partition [d,d+1) at every possible discontinuity of the factors.
    r=Q(2,3)
    cuts={Q(d),Q(d+1)}
    for j in range(n):
        for k in range(int(d/r**j)-1,int((d+1)/r**j)+2):
            for off in (Q(0),Q(1,3),Q(2,3)):
                z=(k+off)*r**j
                if d<z<d+1: cuts.add(z)
    total=Q(0)
    for lo,hi in zip(sorted(cuts),sorted(cuts)[1:]):
        y=(lo+hi)/2
        val=Q(1)
        for j in range(n):
            if y%2<r: val*=Q(12,7)
            elif y%2>=2*r: val*=Q(9,7)
            else: val=0; break
            y/=r
        total+=val*(hi-lo)
    assert total==list(seq(d,n))[-1]
for d,n in product(range(12),range(1,9)): check_interval(d,n)
for j in range(2,13):
    q=2**j
    a=[list(seq(d,j)) for d in range(1,q,2)]
    delta=[v[-1]-v[-2] for v in a]
    assert all(delta[i]==-delta[i+q//4] for i in range(q//4))
    assert sum(x*x for x in delta)/len(delta)==Q(36,2401)*Q(50,49)**(j-2)
print('96 cell integrals and 11 exact parity difference checks passed')
for k in (5,8,12):
    X=1<<k
    n=40*k+(1-40*k)%3
    D=[0.]*(n+1)
    for p in range(3,X,2):
        if any(p%i==0 for i in range(2,int(sqrt(p))+1)): continue
        d=p
        while d<X:
            old=Q(1)
            for j,w in enumerate(seq(d,n),1):
                D[j]+=log(p)*float(w-old)
                old=w
            d*=p
    print(n,max((abs(D[j])/sqrt(X)/(50/49)**(j/2),j) for j in range(n//8+1,n+1)))
