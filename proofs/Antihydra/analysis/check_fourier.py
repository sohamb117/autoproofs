"""Integer checks for the directed tent test and the resonant construction."""
from math import log
from sys import argv

N = int(argv[1]) if len(argv)>1 else 100000
A = 8
x = 8
w = bytearray()
for _ in range(N+120):
    w.append(1-(x&1))
    x += x >> 1
# Lower and upper bounds for f by outward rounding.
D = 1 << 64
lo, hi = 0,D
cost = [0]*N
for i in reversed(range(len(w))):
    lo, hi = (D*w[i]+2*lo)//3,(D*w[i]+2*hi+2)//3
    if i < N:
        cost[i] = min(D*w[i]+lo,A*(2*D-D*w[i]-hi))
total = 0
worst = 2*D
for i,v in enumerate(cost,1):
    total += v
    if i%3==1:
        assert 3*total>2*D*i, i
        if i>=1000 and total//i < worst:
            worst,idx=total//i,i
print("N, certified mean lower bound (rounded for display)",N,total/(2*D*N))
if N>=1000: print("minimum lower bound since 1000 on candidate lengths",worst/(2*D),idx)
# y=m*2^l*(2/3)^j chosen in [3.8,4). Exact cost before j.
for l in (100,500,1000):
    best=1
    for m in range(1,101):
        p,q=m<<l,1
        j=0
        while p>=4*q:
            p*=2
            q*=3
            j+=1
        if 5*p < 19*q: continue
        y=p/q
        num=0
        for r in reversed(range(1,j+1)):
            z=p%q
            num+=min(z,A*(q-z))*3**(j-r)
            p//=2
            q//=3
        assert p==m<<l and q==1
        length=j+l+1-(j+l)%3
        mean=num/(3**j*length)
        if mean<best: best,record=mean,(m,y,length)
    print("l, (m,y,N), mean",l,record,best)
