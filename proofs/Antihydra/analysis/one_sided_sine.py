"""Outward enclosures for the hit cost in the one-sided sine product.
Only the implication from first failure is tested, never a conjectural reverse estimate.
"""
from fractions import Fraction as Q
from math import factorial
from functools import lru_cache

t=Q(2,3)
beta=1/t
# 3.141592653589793 < pi < 3.141592653589794 verified via Machin.
p=Q(3141592653589793,10**15)
P=p+Q(1,10**15)
def atan_box(x):
    v=sum((-1)**l*x**(2*l+1)/(2*l+1) for l in range(14))
    return v,v+x**29/29
a,b=atan_box(Q(1,5));c,d=atan_box(Q(1,239))
assert p<16*a-4*d<16*b-4*c<P

D=10**13
@lru_cache(None)
def sinc(x):
    # Bounds multiplied by D on sin(pi*x/3)/(pi*x/3), 0<=x<=2.
    assert 0<=x<=2
    zl=int((p*x/3)**2*D)
    zh=-(-((P*x/3)**2*D)//1)
    L=H=j=k=D
    for i in range(1,12):
        m=2*i*(2*i+1)*D
        j=j*zl//m;k=-(-k*zh//m)
        if i%2:L-=k;H-=j
        else:L+=j;H+=k
    H+=-(-k*zh//(24*25*D))
    return L,H

def hit_cost(n=1024,times=15):
    # B(x)=prod m(t^j x) for x in [0,1), m(z)=sin(pi(1-z)/3)/sin(pi/3).
    # Bound m(-r) B((1+2r)/3) / B(r), 0<=r<1.
    # Isolate the j=0 cancellation before estimating each closed cell.
    result=Q(2)
    for i in range(n):
        lo,hi=Q(i,n),Q(i+1,n)
        r=min((1+v)*sinc(1+v)[0] for v in (lo,hi))/sinc(Q(1))[1]
        r*=t*sinc(t*(1-lo))[0]/sinc(1-hi)[1]
        x=lo;y=(1+2*hi)/3
        for _ in range(1,times):
            x*=t;y*=t
            r*=(1-y)*sinc(1-y)[0]/((1-x)*sinc(1-x)[1])
        # For an individual r, sin(v)/v decreases, so each remaining
        # ratio >= (1-b*(1+2r)/3)/(1-b*r) >= 1-b/3 for b=t^j.
        result=min(result,r*(1-t**times))
    print('hit factor lower bound, rounded down',int(result*10**9)/10**9)
    vals=sum(Q(79,100)**n/factorial(n) for n in range(12))
    print('lower bound times partial exp(.79)',float(result*vals))
    return result*vals>1
if __name__=='__main__':print('certified',hit_cost())

def compare(seed,F):
    from weighted_energy import orbit
    from math import log
    Y,K=orbit(seed,F)
    H=Y[-1]; X=Q(2*H+1,2)
    assert H<<F==(seed-1)*3**F+sum(((y%2)<<i)*3**(F-i-1) for i,y in enumerate(Y[:-1]))
    fail=F==3*K[-1]+1
    assert min(3*k-i for i,k in enumerate(K[:-1]))>=0
    low=high=Q(1)
    for j in range(F):
        v=X*t**j
        n=int(v)
        r=v-n
        u=Y[F-j-1]&1
        assert n==Y[F-j] and n%3==2*u
        assert int(t*v)==Y[F-j-1] and t*v%1==(u+2*r)/3
        # (H,H+1) contains no component of the step function E_F.
        assert t**j*(H+1)<=n+1
        if fail:assert 3*(K[-1]-K[F-1-j])<=j
        x=1+r if u else 1-r
        low*=x*sinc(x)[0]/sinc(Q(1))[1]
        high*=x*sinc(x)[1]/sinc(Q(1))[0]
    end=X*t**F
    delta=end%1
    z=3*min(delta,1-delta)
    low*=z*p/3*sinc(z)[0]/D*beta**F
    high*=z*P/3*sinc(z)[1]/D*beta**F
    if seed==8:
        assert Y[0]==7 and Y[4]==39 and Q(208,27)<=end<=Q(640,81)
        assert delta>Q(1,2) and 2*(1-delta)>=Q(16,81)
    else:assert end<Q(208,27) or end>Q(640,81)
    assert 0<low<=high and high/low<1+Q(1,10**7)
    print('seed,F,credit',seed,F,3*K[-1]-F,'log ratio approximate',
          log(float(low)),log(float(high)),'threshold',float(Q(7,50)*F-2))
if __name__=='__main__':
    # log(3/2) > 2/5 + 2/375 and log(16/81) > -2.
    assert Q(2,5)+Q(2,375)-Q(79,300)>Q(7,50)
    assert sum(Q(2)**n/factorial(n) for n in range(5))*Q(16,81)>1
    for a,n in [(6,4),(10,7),(30,10),(8,400)]:compare(a,n)
