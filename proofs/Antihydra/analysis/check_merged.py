"""Rational checks for merged.md, with exhaustive small pattern tests."""
from fractions import Fraction as F
from itertools import combinations,product

def log_bounds(x):
    assert x>=1
    t=(x-1)/(x+1)
    s=sum(2*t**i/i for i in range(1,401,2))
    return s,s+2*t**401/(401*(1-t*t))

def pair_cost(z,u,l):
    assert 4*z/(l-z)*(u/l+u**2/(l*(l-1)))<1
def upper(x):return log_bounds(x)[1]
def lower(x):return log_bounds(x)[0]

assert 3**1000<2**1585
assert 1-F(585,869)-F(1585,1000)*F(206,1000)>F(3,10000)
pair_cost(F('.16'),F('.6'),F('1.241'))
pair_cost(F('.095'),F(1),F('1.31221'))
a=5*upper(F('1.241'))+upper(F(100,16))+F('1.4')*upper(F(10,6))
b=5*upper(F('1.31221'))+F('1.03')*upper(F(1000,95))-F('.03')*lower(F(140,3))-F('1.37')*lower(F(140,137))
assert a<F('3.628') and b<F('3.639')
c=1/(F('3.64')*upper(F('1.869')))
assert c>F('.439')
print(float(a),float(b),float(c))

def runs(mask):
    last=0
    for i,x in enumerate(mask):
        if x and not last:l=i
        if last and not x:yield l,i
        last=x
    if last:yield l,len(mask)

for n in range(1,11):
    for mask in product((0,1),repeat=n):
        adj=[i for i in range(n) if not mask[i] and any(mask[max(0,i-1):i+2])]
        assert sum(min(2,r-l) for l,r in runs(tuple(1-x for x in mask)) if l>0 and r<n)==sum(1 for i in adj if any(mask[:i]) and any(mask[i+1:]))
        for size in range(len(adj)+1):
            for choice in combinations(adj,size):
                extended=[v or i in choice for i,v in enumerate(mask)]
                assert all(any(mask[l:r]) for l,r in runs(extended))
print('adjacency tests passed')

from check_harmonic import orbit
from check_five import vertices
for k in range(1,9):
    q=5**k
    n=5**(k-1)
    assert pow(2*pow(3,-1,q),n,q)==q-1
    steps=[pow(2*pow(3,-1,q),i,q)*pow(3,-1,q)%q for i in range(n)]
    assert len({min(x,q-x) for x in steps})==n
    assert {x%5 for x in steps}<={2,3}
    for x in (7,21):
        e=0
        seen=set()
        bits=orbit(x,n)[1]
        for i,(left,_) in enumerate(vertices(bits,q,x)):
            seen.add(left)
            if i:e+=bits[i-1]
            assert len(seen)**2>=4*e
print('fixed-prime edge checks passed')
