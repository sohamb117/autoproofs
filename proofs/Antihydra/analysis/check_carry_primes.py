"""Small exact checks of the carry formula, its prime projection and the numerical margins."""
from collections import Counter
from itertools import product
from math import log,pi,ceil
from fractions import Fraction as F

def orbit(d,n):
    for _ in range(n):
        yield d%2
        d=(3*d+d%2)//2

def carry(w):
    a=Counter({0:1})
    for b in w:
        t=Counter()
        for y,m in a.items():
            for c in ([0] if b else range(-2,3)):
                if (y+c)%2==0:
                    t[(3*y+c)//2]+=m*(1 if b else 3-abs(c))
        a=t
    return a

def direct(w):
    n=len(w)
    vals=[sum(u*2**i*3**(n-i-1) for i,u in enumerate(digits))
          for digits in product(*[([0] if b else range(3)) for b in w])]
    assert len(set(vals))==len(vals)
    return Counter((x-y)//2**n for x in vals for y in vals if (x-y)%2**n==0)

for n in range(1,7):
    words={tuple(orbit(d,n)) for d in range(2**n)}
    assert len(words)==2**n
    for w in words:
        a=carry(w)
        assert a==direct(w)
        assert max(a.values())==a[0]==3**w.count(0)
        assert sum(a.values())*2**n>=a[0]**2
        for i in range(1,n):
            assert sum(a.values())<=sum(carry(w[:i]).values())*sum(carry(w[i:]).values())
for d in (7,21):
    w=tuple(orbit(d,4))
    a=carry(w)
    print(d,w,F(sum(a.values()),a[0]),a)
for p in (7,11,23,67):
    for y,z in product(range(-24,25),repeat=2):
        roots=sum(pow(r,11,p)==y*pow(z,10,p)%p for r in range(p))
        s=0
        if p%11==1 and y*z%p:
            s=11*(pow(y,(p-1)//11,p)==pow(z,(p-1)//11,p))-1
        assert roots-1==s
N=10**6
L=log(N)
glog=2*log(3)/3-log(2)
assert glog-log(1.5)/11>.002
assert glog-log(13.08)/66-65*log(4/3)/N>1/4000
assert 13.08**3<3**132/2**198
bound=1584*(1e5/.09*L**2/N**4+60*N**(-20.)+1/.09/N**9)
print("upper bound per horizon",bound)
assert bound<N**-2/2
assert (11/(2*pi)+2)*50+(121/(8*pi)+2)*11+121+550<2000
