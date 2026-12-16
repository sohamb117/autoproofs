"""Check the run coordinates and the alternative one-term-per-even tuple."""
from math import gcd
from collections import Counter
from itertools import groupby
counts=Counter()
def check(x,n):
    xs=[x]
    for _ in range(n):
        xs.append(3*xs[-1]//2)
    switches=[i for i in range(1,n) if (xs[i]^xs[i-1])&1]
    if not switches:return
    s,t=switches[0],switches[-1]
    u=(x-(x&1))//2**s
    v=(xs[t]-(xs[t]&1))//2**(n-t)
    terms=[3**t*u]+[((xs[i-1]&1)-(xs[i]&1))*2**(i-s)*3**(t-i) for i in switches]+[-2**(n-s)*v]
    assert sum(terms)==0 and gcd(*terms)==1
    assert xs[n]-(xs[t]&1)==3**(n-t)*v
    counts['run tuples']+=1
    if len(terms)==4:
        X=3**s*u; Y=2**(n-t)*v
        sig=2*(x%2)-1
        assert 3**(t-s)*(X+sig)==2**(t-s)*(Y+sig)
        counts['OEO' if sig==1 else 'EOE']+=1
for x in range(2,2050):
    for n in range(2,20):check(x,n)
print(counts)
d=7; prev=None;r=k=0
v=7
for i in range(100000):
    w=d%2
    r+=w!=prev
    k+=w;prev=w
    if i<400:
        if w:
            R=i
            v=(3*d+1)//2
            if i==0: total=7*3+1
            else:total=total*3**(i-old)+2**i
            old=i
        assert v%2**(i-R)==0 and total==2**(i+1)*(v//2**(i-R))
    d=(3*d+w)//2
assert (r,k)==(50051,50159)
assert 3**1000<2**1585
assert 100000*(1-.01*.585)-1.48*r-1.01*6-.03>25332
print('100000 inputs:',r,'runs,',k,'even')
