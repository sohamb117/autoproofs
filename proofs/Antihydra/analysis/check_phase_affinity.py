"""Integer interval certificate for all common phases. Requires numpy."""
from fractions import Fraction as F
from math import isqrt, factorial
import numpy as np
from check_affinity import atan_bounds

N=2048
S=10**7
a,b=atan_bounds(5)
c,d=atan_bounds(239)
assert F(355,113)-F(3,10**7)<16*a-4*d<16*b-4*c<F(355,113)
assert 1414213562**2<2*10**18<1414213563**2
assert F(22,7)**21/factorial(21)<F(1,10**8)
def weights(i):
    t=F(min(2*i+1,2*N-2*i-1),N)*F(355,113)
    term=c=F(1)
    for j in range(1,11):
        term*=-t*t/((2*j-1)*(2*j))
        c+=term
    p=F(1,2)+F(1414213562,3000000000)*c+F(8,5*N)+F(1,10**6)
    return [isqrt(int(S*S*p*r/3))+1 for r in (1,2)]

w=np.array([weights(i) for i in range(N)],dtype=np.int64)
assert w.min()>0 and w.max()<S and 4*S*S+S<2**63
u,v=w.T
z,h=np.roll(w,N//2,axis=0).T
best=0
for t in range(0,N,32):
    x=((3*np.arange(N)[None,:]-np.arange(t,t+32)[:,None]-1)//2)%N
    y=np.arange(32)[:,None]
    other=(x+N//2)%N
    V=np.full(x.shape,S,dtype=np.int64)
    for step in range(64):
        B=np.maximum(V,np.roll(V,-1,axis=1))
        B=np.maximum(B,np.roll(B,-1,axis=1))
        X=B[y,x]
        Y=B[y,other]
        V=(np.maximum(u*X+h*Y,v*X+z*Y)+S-1)//S
        assert V.max()<=2*S
    best=max(best,int(V.max()))
print('uniform 64-step bound',best,'/',S)
assert 6*best<S
assert 6**25>2**64
assert 513<6**4
assert 3**1000<2**1585
