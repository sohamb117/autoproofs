"""Small exact tests of weighted consecutive cuts. No analytic inputs."""
from itertools import product
from math import gcd
from fractions import Fraction as F
p=1000003
def orbit(n,seed=7):
    x=seed
    w=[]
    for i in range(n):
        w.append(x%2)
        x=(3*x+w[-1])//2
    return w,x

def rank(rows):
    basis={}
    for row in rows:
        for i,x in enumerate(row):
            if x%p==0:continue
            if i not in basis:
                basis[i]=[v*pow(x,-1,p)%p for v in row]
                break
            row=[(y-x*z)%p for y,z in zip(row,basis[i])]
    return len(basis)

def test(w,q,m,D):
    n=len(w)
    pref=[6*3**n]
    for i,x in enumerate(w):
        pref.append(pref[-1]+(1+x)*2**i*3**(n-1-i))
    def build(end,j,budget):
        if j==1:
            yield [pref[end]]
            return
        base=1
        if j>m:
            cost=0
            base=0
            while cost<5000:
                base+=1
                cost+=585+1000*w[end-base]
        for r in range(budget//j+1):
            s=end-base-r
            assert s>=0
            for y in build(s,j-1,budget-r*j):
                yield y+[pref[end]-pref[s]]
    indices=[f for f in product(*(range(D//i+1) for i in range(2,q+1))) if sum(i*j for i,j in enumerate(f,2))<=D]
    rows=[]
    for y in build(n,q,D):
        assert min(y)>0 and sum(y)==pref[-1] and len(set(y))==q and y[0]>sum(y[1:])
        e=[1]+[0]*q
        for x in y:
            for j in range(q,0,-1):
                e[j]=(e[j]+x*e[j-1])%p
        rows.append([product_mod(e,f) for f in indices])
    assert rank(rows)==len(indices)==len(rows)
    print(n,q,m,D,len(rows))

def product_mod(e,f):
    z=1
    for i,j in enumerate(f,2):z=z*pow(e[i],j,p)%p
    return z

for n,q,m,D in [(45,4,2,16),(70,5,3,18),(90,6,3,19)]:
    for w in [orbit(n)[0],[0]*n,[1]*n]:
        test(w,q,m,D)
checked=0
for seed in (7,21,35,77):
    w,x=orbit(64,seed)
    assert (seed-1)*3**64+sum((1+b)*2**i*3**(63-i) for i,b in enumerate(w))==2**64*(x-1)
    for s in range(63):
        _,d=orbit(s,seed)
        for t in range(s+1,64):
            A=2**s*(d-1)*3**(64-s)
            B=sum((1+w[i])*2**i*3**(63-i) for i in range(s,t))
            C=2**64*(x-1)-A-B
            assert C%3 and (2**s*(d-1))%gcd(A,B,C)==0
            checked+=1
print('gcd tests',checked)
# Conservative margins in units of n. l/n^.5 and n^-.5 < 10^-9.
a=F(5849,10000);b=F(1585,1000);h=F(9183,10000)
eps=F(1,10**9)
assert h*F(92,100)/F(99,100)+10*eps<F(854,1000)
assert F(8,100)+(b/4096+10*eps)/a<F(807,10000)
assert 30*4096*1000000<2**40
assert F(854,1000)+F(101,100)*(F(807,10000)*b+F(2,10**6))+F(585,100000)+100*eps<F(991,1000)
