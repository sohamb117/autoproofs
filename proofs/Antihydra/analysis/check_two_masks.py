"""Finite arithmetic checks for two_masks.md. No analytic claims tested."""
from fractions import Fraction as F
from itertools import product
def sums(h,k):
    S={0}
    for j in range(h):
        S={3*x+e*2**j for x in S for e in range(k+1)}
    return S
for h in range(1,11):
    m=3**h
    S=sums(h,2)
    assert len(S)==len({x%m for x in S})==m
    assert all(x in S for x in range(2*m//3,4*m//3-2**(h+1)+1,2))
    if h<=8:
        B=sums(h,1)
        assert all(2*y-x not in B for x in B for y in B if x!=y)
print('interval, residue and binary checks passed')
for d,b in [(6,3),(8,4),(10,5)]:
    m=3**d
    M=3**(d-b)
    Q=m*M
    ts={M*u+2**b*v for u in sums(b,2) for v in sums(d-b,1)}
    vs=[v for v in sums(d-b,1) if v%3!=0]
    residues={(2**d*t-m*2**b*v)%Q for t in ts if t%3!=0 for v in vs}
    assert residues and len(residues)==sum(t%3!=0 for t in ts)*len(vs)
    print(d,b,len(residues),'distinct classes')
beta=F(17,40)
assert 2**10000>3**6309
r=F(6309,10000)*(1-beta)
assert beta+2*r>2-2*beta+F(5,10000)
assert (beta+r)*F('8.55')>F('6.73')
assert beta*F('.334')<F('.142')
assert F(2,3)<F('.79')<F('.82')<F(4,3)
assert F(3,1)*(F('1.0001')**18-1)<F('.01')
print('exponent and interval margins passed')
