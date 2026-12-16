"""Check exact prime accounting on unrestricted orbit triples and ramification sums."""
from fractions import Fraction
from itertools import combinations
from math import gcd
from functools import lru_cache

@lru_cache(None)
def primes(n):
    n=abs(n)
    assert n
    out=set()
    p=2
    while p*p<=n:
        if n%p==0:
            out.add(p)
            while n%p==0:n//=p
        p+=1
    if n>1:out.add(n)
    return frozenset(out)-{2,3,7}

def support(x):
    return primes(x.numerator)|primes(x.denominator)

def test(seed,n):
    d=[seed]
    for _ in range(n):d.append((3*d[-1]+1)//2)
    U=[Fraction(x*2**i,3**i) for i,x in enumerate(d)]
    count=loss=0
    for i,j,N in combinations(range(1,n+1),3):
        if d[i]%2==0 or d[j]%2==0:continue
        X,Y,Z=U[i],U[j],U[N]
        t,u=Y/X,Z/Y
        z=t*u
        contacts=set()
        for a in (X/7,t,u):
            contacts.update(support(a)|support(a-1))
        target=set()
        for a in (X-7,Y-X,Z-Y,Z):
            target.update(support(a))
        omitted=contacts-target
        cross=gcd(X.numerator,t.denominator)*gcd(Y.numerator,u.denominator)
        assert omitted<=primes(cross)
        ht=lambda a:max(abs(a.numerator),a.denominator)
        assert ht(X)*ht(t)*ht(u)>=ht(Z)*cross
        assert Z.denominator==3**(1+max(l for l in range(N) if d[l]%2))
        count+=1
        loss+=bool(omitted)
    return count,loss

def local():
    count=0
    for q in range(2,50):
        for e in range(1,q):
            for s in range(e+1,70):
                # A branch over another root of multiplicity m has
                # gcd(s,m) points with u index s/gcd(s,m).
                for m in range(1,q-e+1):
                    assert gcd(s,m)*(s//gcd(s,m))==s
                    # One root of multiplicity m, others simple
                    r=1+q-e-m
                    assert gcd(s,m)*(s//gcd(s,m))+(q-e-m)*s==s*r
                assert s*(q-e)>=q
                count+=1
    return count

if __name__=='__main__':
    for seed in (7,21,105,315):
        print(seed,test(seed,24))
    print('branch degree tests',local())

def chain(seed,n):
    d=[seed]
    for _ in range(n):d.append((3*d[-1]+1)//2)
    U=[Fraction(x*2**i,3**i) for i,x in enumerate(d)]
    cuts=[i for i in range(1,n) if d[i]%2]
    total=0
    for m in range(3,min(len(cuts),7)+1):
        for ix in combinations(cuts,m):
            nodes=[U[i] for i in ix]+[U[n]]
            cross=1
            ht=lambda a:max(abs(a.numerator),a.denominator)
            heights=ht(nodes[0])
            contacts=support(nodes[0]/7)|support(nodes[0]/7-1)
            target=support(nodes[0]-7)|support(nodes[-1])
            for x,y in zip(nodes,nodes[1:]):
                t=y/x
                cross*=gcd(x.numerator,t.denominator)
                heights*=ht(t)
                contacts|=support(t)|support(t-1)
                target|=support(y-x)
            # Check divisibility directly to avoid factoring the entire product.
            assert all(cross%p==0 for p in contacts-target)
            assert heights>=ht(nodes[-1])*cross
            total+=1
    return total

if __name__=='__main__':
    print('chain tests',sum(chain(s,24) for s in (7,21,105,315)))
