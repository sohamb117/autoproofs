"""Check tree heights using exact rational arithmetic for every pair of starts."""
from fractions import Fraction as Q
from itertools import combinations
from math import lcm,prod,log2
from functools import cache

@cache
def factor(n):
    return list(factors(n))

def factors(n):
    assert n>0
    while n%3==0:
        n//=3
    while n%2==0:
        n//=2
    p=5
    while p*p<=n:
        if n%p==0:
            e=0
            while n%p==0:
                n//=p
                e+=1
            yield p,e
        p+=2
    if n>1: yield n,1

def run_vertices(N):
    d=7
    prev=-1
    for i in range(N+1):
        w=d%2
        if prev!=w and i:
            q=d+w
            r=(q&-q).bit_length()-1
            yield (i,r,Q(2,3)**i*q)
        d=(3*d+w)//2
        prev=w

def check(u,v):
    s,r,x=u
    t,h,y=v
    a=Q(2,3)
    assert 7<x<8 and 7<y<8 and a**(s+r)/3<=abs(x-y)<=a**(s+r)
    X=[int(j*3**t) for j in (0,7,x,y)]
    edges=list(combinations(range(4),2))
    D=[abs(X[i]-X[j]) for i,j in edges]
    # Every 3-edge set on four vertices touching all vertices is a tree.
    trees=[prod(D[j] for j in B) for B in combinations(range(6),3)
           if len({k for j in B for k in edges[j]})==4]
    assert len(trees)==16
    L=lcm(*trees)
    H=Q(L,min(trees))
    assert H.denominator==1
    primes={p for d in D for p,k in factor(d)}
    excess=1
    for p in primes:
        if p<=3: continue
        k=p
        w=0
        while True:
            loss=4-len({z%k for z in X})
            if not loss: break
            w+=loss
            k*=p
        assert L%p**w==0 and L%p**(w+1)
        excess*=p**(w-1)
    remainder=L
    for p in (2,3):
        while remainder%p==0: remainder//=p
    direct=1
    for p in sorted(primes):
        assert remainder%p==0
        remainder//=p
        while remainder%p==0:
            remainder//=p
            direct*=p
    assert remainder==1 and direct==excess
    rad=prod(p for p in primes if p>3)
    assert L==3**(3*t-s-t)*2**(s+r+t+h)*rad*excess
    assert H*8*Q(3,2)**t >= rad*excess*3**r*2**h
    return log2(excess),s,t

if __name__=='__main__':
    vals=[check(u,v) for u,v in combinations(run_vertices(39),2)]
    print(len(vals),'pairs. Largest excess in bits and indices:',max(vals))
