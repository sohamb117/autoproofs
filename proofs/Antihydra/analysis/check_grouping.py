"""Finite checks of the grouping argument. Logs scaled by L, real slack from exact absolute tail sums."""
from itertools import combinations
from math import log2
from fractions import Fraction as F

def partitions(items):
    if not items:
        yield ()
        return
    x, *rest = items
    for p in partitions(rest):
        yield ((x,),) + p
        for j, group in enumerate(p):
            yield p[:j] + ((x,) + group,) + p[j+1:]

def W(rows):
    return sum(sum(col)-max(col) for col in zip(*rows))

def check(x,y,L):
    start = 3*(x-y)
    errors = []
    for s in range(L):
        c = y%2-x%2
        if c:
            errors.append((s,c*F(2,3)**s))
        x,y = 3*x//2,3*y//2
    if len(errors)>5 or start>=2**L:
        return None
    terms=[start]+[z for s,z in errors]+[-3*F(2,3)**L*(x-y)]
    assert sum(terms)==0
    bound=max(start,-terms[-1])
    if bound>=2**L:
        return None
    b=log2(3)
    e=[(log2(bound),0,0)]+[((1-b)*s,-s,b*s) for s,z in errors]+[(log2(bound),-L,b*L)]
    assert abs(W(e)-(log2(bound)-L))<1e-8
    # Raise each real upper bound to cover the absolute sum of all
    # terms no larger than it, including ties. This covers every subset.
    e=[(log2(sum(abs(t) for t,row in zip(terms,e) if row[0]<=r)),u,v)
       for r,u,v in e]
    if W(e)>=-1e-8:
        return None
    from functools import lru_cache
    @lru_cache(None)
    def group(g):
        assert sum(terms[i] for i in g)
        row=tuple(map(max,zip(*(e[i] for i in g))))
        assert log2(abs(sum(terms[i] for i in g)))<=row[0]+1e-8
        return row
    def score(p):
        rows=[group(g) for g in p]
        return W(rows)/(len(p)-1),rows
    q,rows=min(score(p) for p in partitions(list(range(len(e)))) if len(p)>1)
    assert q<0 and len(rows)>=3
    for r in range(1,len(rows)+1):
        for d in combinations(rows,r):
            assert W(d)<=(r-1)*q+1e-8
    return len(rows)<len(e)

results=[check(x,y,L) for x in range(2,19) for y in range(x) for L in range(3,18)]
print('tested',len(results)-results.count(None),'strictly grouped',results.count(True))
d=21
orbit=[]
for i in range(7):
    orbit.append(d)
    d=(3*d+1)//2
assert orbit==[21,32,48,72,108,162,243]
