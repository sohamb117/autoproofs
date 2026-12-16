"""Exact verification of the branching and moment inequalities."""
from fractions import Fraction as F
from functools import lru_cache
def value(b):
    return min(100,max(0,b))**2

# 212^L times the best weighted, discounted value. Discount 50/53, cost 1/4.
@lru_cache(None)
def score(y,b,L):
    if L==0:return 0
    if y%2:
        return 200*score((3*y+1)//2,b+1,L-1)
    return max(212**L*value(b),
               200*score(3*y//2,b-2,L-1)+50*score(3*y//2+1,b+4,L-1))
def verify():
    for c,D in ((0,8),(2,20)):
        worst=F(10000)
        for r in range(1,D+1):
            for b in range(1,101):
                q=F((200 if c==0 else 50)*score(c-2,b+3*c-2,r),212**(r+1))
                if r<D:q+=F(50 if c==0 else 200,212)*F(50,53)**r*value(b+3*(2-c)-2+r)
                worst=min(worst,q/value(b))
                assert q>=value(b)
            score.cache_clear()
        print('short digit, limit, minimum ratio',c,D,float(worst))
    assert F(53,50)**12>2
    assert (F(53,50)**21*10000*4**21)<2**60

# Enclose binary log of a positive rational via the atanh series.
@lru_cache(None)
def logbounds(x):
    k=0
    while x>=2:x/=2;k+=1
    while x<1:x*=2;k-=1
    def series(a):
        v=(a-1)/(a+1)
        return 2*sum(v**i/i for i in range(1,25,2))
    a=series(x);b=series(F(2))
    err=F(1,10**12) # 2 * 3^-25 / (25*(1-1/9))
    return k+a/(b+err),k+(a+err)/b

def moments():
    x=F(157,100);L=13
    Z=[F(1)];Y=[F(0)]
    for l in range(1,L+1):
        A,B=Z,Y;n=len(A);Z=[];Y=[]
        for i in range(n):
            a,b,c=[(3*i+j)%n for j in range(3)]
            Z.extend([A[a]+x*x*A[b]/16,x*A[c]])
            Y.extend([B[a]+x*x*(B[b]+2*A[b])/16,x*(B[c]+A[c])])
    scale=10**9
    def avg(it):
        return F(sum(v*scale//1 for v in it),scale*L*2**L)
    lo=avg(y/z for y,z in zip(Y,Z))
    gain=avg(logbounds(z)[0] for z in Z)-(lo+F(1,scale))*logbounds(x)[1]
    assert lo>F('.668') and gain>F('.003')
    print('mean cost, gain lower bounds',float(lo),float(gain))
    r=F(9,5)
    assert ((1+r+r*r/64)/2)**3/r**2<F('.964')**3
if __name__=='__main__':verify();moments()
