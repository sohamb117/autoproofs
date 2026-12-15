"""Exact rational data selecting the phase of the band test, without orbit bits."""
from fractions import Fraction as Q
from mellin_interval import t,b,int_D,f
from math import comb
lo=39*t**4
hi=40*t**4

def Jcoeff(a,c):
    # For x in [a,c], J(x)=x^2+lin*x+const.
    j=1
    n=[]
    while c*t**j>=1:
        r=int(a*t**j)
        assert r<=a*t**j<=c*t**j<r+1
        n.append(r)
        j+=1
    return n,-sum(n),sum(b**j*r*(r+1)/2 for j,r in enumerate(n,1))

def check():
    assert 7<lo<hi<8
    n,p,q=Jcoeff(lo,hi)
    h,r,s=Jcoeff(lo/2,hi/2)
    assert n==[5,3,2,1,1] and h==[2,1,1]
    assert p-r+Q(15,2)==-Q(1,2)
    assert q-2*s-28==Q(337,32)
    # d=distance to the nearest integer, in [0,1/2].
    # d^2 - f(2d)/2 + f(3d)/3 is affine on each half interval.
    for j in (0,1):
        left=Q(j,3);right=min(Q(1,2),Q(j+1,3))
        for d in (left,(left+right)/2,right):
            assert d*d-f(2*d)/2+f(3*d)/3==max(0,2*d-Q(2,3))
            assert d*d==f(d)-f(2*d)/2
    for x in [lo,(lo+hi)/2,hi]:
        assert int_D(x)-2*int_D(x/2)+f(x)/2==Q(337,32)-x/2
    # After the first four rounds the contact constraints leave
    # 7 -> 11 -> 17 -> 26 -> 39. No infinite survivor can hit an integer:
    # an integer at any stage becomes odd after finitely many 3/2 scalings.
    for x,y in zip((7,11,17,26),(11,17,26,39)):
        assert (3*x+1)//2==y
    for a in (6,10,30):
        assert not (a-1<=lo and hi<=a)
    print('contact interval',lo,hi,'intercept',q-2*s-28)
if __name__=='__main__':check()
