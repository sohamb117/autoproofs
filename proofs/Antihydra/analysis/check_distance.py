"""Finite arithmetic checks for distance.md. The asymptotic proof uses Evertse–Ferretti."""
from fractions import Fraction as F
from math import log2, log, ceil
from random import Random
from itertools import combinations

rng=Random(8)
C=4*9**9/8**8
assert 1/(log(1.732)*log(C))>.402
assert .8*.732>log2(1.5)
assert 3**1000<2**1585
b=F(1585,1000)
assert -F(1,5)+b/8<-F(18,10000)<-4*F(1,3200)
assert (F(4,5)+b+F(1,10))/4<1
assert log2(3)/8-.2<-.0018
def val(z,p):
    n=0
    assert z
    while z%p==0:
        n+=1
        z//=p
    return n

def test(u,v,T):
    d=u-v
    assert d>0 and (3*d)**5<=2**(4*T)
    powers=[]
    for i in range(T):
        s=(v%2)-(u%2)
        if s:powers.append((i,s))
        u+=u//2
        v+=v//2
    assert powers
    X=[F(3*d)]+[s*F(2,3)**i for i,s in powers]
    n=len(X)
    total=sum(X)
    assert total==3*F(2,3)**T*(u-v)
    assert val(total.numerator,2)>=T
    if n<=10:
        for k in range(1,n+1):
            assert all(sum(z)!=0 for z in combinations(X,k))
    logs=[[log2(3*d),-val(total.numerator,2),-val(3*d,3)*log2(3)]]
    bounds=[[.8,-1,0]]
    for i,s in powers:
        grid=(8*n*i//T)/(8*n)
        logs.append([-log2(1.5)*i,-i,log2(3)*i])
        bounds.append([-log2(1.5)*grid,-grid,log2(3)*(grid+1/(8*n))])
    assert all(a<=z*T+1e-9 for row,l in zip(logs,bounds) for a,z in zip(row,l))
    mean=[sum(col)/n for col in zip(*bounds)]
    weighted=[[(z-c)/4 for z,c in zip(row,mean)] for row in bounds]
    assert sum(max(col) for col in zip(*weighted))<1
    twisted=sum(max(row[i]-4*T*wt[i] for row,wt in zip(logs,weighted)) for i in range(3))
    assert twisted < -4*T/(3200*n)
    if n==2:
        r,s=powers[0]
        assert val(d,2)==r
        assert (3**(r+1)*(d>>r)+s)%(1<<(T-r))==0
    return n==2

total=single=0
for T in range(3,13):
    for v in range(64):
        for d in range(1,12):
            if (3*d)**5<=2**(4*T):
                single+=test(v+d,v,T);total+=1
for T in [16,48,64,128,256,512]:
    for _ in range(20):
        v=rng.getrandbits(2*T)
        d=rng.randrange(1,2**int(.8*T-2))
        single+=test(v+d,v,T);total+=1
print('Checked',total,'signed orbit differences, including',single,'single mismatches.')
