"""Exact checks of the height cancellation and degree optimization."""
from fractions import Fraction as F
from math import gcd
from itertools import combinations
b=F(158497,100000)
assert 3**100000<2**158497
def bound(x,adj):
    best=(0,())
    for D in range(2,32):
        for d in range(1,D+1):
            for r in range(1,d+1):
                for s in range(r+1,D+1):
                    h=min(F(1,D),x*s/(r*d)) if adj else F(1,D)
                    best=max(best,(b*((min(x,h*r*d/s) if adj else x)*(1-F(1,r))+h),(D,d,r,s)))
    print(x,best,float(best[0]))
    assert best[0]<1 and b*(x+F(1,32))<1
bound(F(571,1000),False)
bound(F(5938,10000),True)
a=F(2,3)
total=0
for seed in [7,21,19215,47887]:
    d=[seed]
    for _ in range(64):d.append((3*d[-1]+1)//2)
    U=[x*a**i for i,x in enumerate(d)]
    for i,j,N in combinations(range(1,65),3):
        if d[i]%2==0 or d[j]%2==0:continue
        X,Z=U[i],U[N]
        B,C=U[j]-X,Z-U[j]
        assert a**i/3<=B<=a**i and a**j/3<=C<=a**j
        assert B.numerator%(2**(i+1))==2**i
        assert C.numerator%(2**(j+1))==2**j
        assert B.denominator==U[j].denominator and C.denominator==Z.denominator
        G=gcd(X.numerator,Z.numerator)//2**i
        H=(X/Z).denominator
        assert H*G*2**i==Z.numerator
        assert X.numerator//2**i * (Z.numerator//2**N) % G==0
        total+=1
print(total,'triples')
