"""One-sided real intervals and Fourier coefficients of a dilation sum.
All enclosures in inspect() and tails() are rational. fourier_sample uses
floating point separately, solely to check signs and normalizations.
"""
from fractions import Fraction as Q
from weighted_energy import orbit
from math import isqrt

t=Q(2,3)
b=1/t

def frac(x):
    return x%1

def f(x):
    u=frac(x)
    return u*(1-u)

def int_D(x):
    # J(x)= integral_0^x D(v) dv where D(v) = sum_{j>=1} {t^j v}.
    m=t
    total=0
    while m*x>=1:
        total+=(x-f(m*x)/m)/2
        m*=t
    return total+m*x*x*3/2

def D(x):
    m=t
    total=0
    while m*x>=1:
        total+=frac(m*x)
        m*=t
    return total+3*m*x

def remainder(x,n=64):
    return sum(t**j*f(x*b**j)/2 for j in range(n))

def curvature(fn,x,h,d=Q(1,2)):
    return (fn(x)-fn(x-h))/h-(fn(x+d)-fn(x))/d

def log_bounds(x,n=56):
    # positive x with |(x-1)/(x+1)|<1.
    z=(x-1)/(x+1)
    s=sum(2*z**j/j for j in range(1,2*n,2))
    e=2*abs(z)**(2*n+1)/((2*n+1)*(1-z*z))
    return s-e,s+e

def trend_bounds(x,h,d):
    # Curvature for x/2 log_beta(x) after removing its linear part.
    left=log_bounds(1-h/x)
    right=log_bounds(1+d/x)
    a,c=log_bounds(b)
    num=[-(x-h)/h*u-(x+d)/d*v for u in left for v in right]
    return min(z/(2*p) for z in num for p in (a,c)),max(z/(2*p) for z in num for p in (a,c))

def inspect(a,F,L):
    Y,K=orbit(a,F)
    H=Q(Y[-1]);h=b**L;d=Q(1,2)
    assert h<H and 4<=L<=F
    fail=3*K[-1]+1==F
    assert all(3*k>=i for i,k in enumerate(K[:-1]))
    assert Y[0]*b**F<=H<H+1<=(Y[0]+1)*b**F
    if a==8:
        assert (Y[0],Y[4])==(7,39) and 39*t**4<=H*t**F<(H+1)*t**F<=40*t**4
        assert [int(H*t**(F+j)) for j in range(1,7)]==[5,3,2,1,1,0]
        assert D(H)==K[-1]+2
        assert (int_D(H+d)-int_D(H))/d==D(H)+d
    r=sum(frac(H*t**j) for j in range(1,L+1))
    assert r+2*frac(H*t**L)==K[F]-K[F-L]
    J=curvature(int_D,H,h)
    # 1/4 is sum_{j=1}^{L-1} beta^{j-L}/8 rounded up.
    assert J>=L*Q(1,2)-r-Q(1,4)-1-d
    lo,hi=trend_bounds(H,h,d)
    assert hi<0
    c=curvature(remainder,H,h)
    err=Q(3,8)*t**64*(1/h+1/d)
    assert c<=Q(1,2)+Q(3,8)/h
    left=J-hi-c-err
    right=J-lo-c+err
    assert right-left<Q(1,10**9)
    target=Q(L,6)-2
    if fail:
        assert 3*(K[F]-K[F-L])<L
        assert left>target
    print(a,F,L,'H bits',int(H).bit_length(),'real secant',round(float(J),7),
          'periodic secant',round(float(left),7),'failure threshold',round(float(target),7))
    return left,right

def tails():
    # F>=400, H>=7*b^F>2^230; L=floor(F/2), h<=sqrt(H).
    # 15<omega=2pi/log(beta)<16, log(beta)>2/5.
    lo,hi=log_bounds(b)
    assert Q(2,5)<lo<=hi<Q(41,100)
    assert 15*hi<2*Q(314,100) and 2*Q(22,7)<16*lo
    assert 7*b**400>2**230
    # |zeta(i omega n)| <= 2 sqrt(n) (log n + 7).
    # Low modes through H^(1/4) cost <=20 (log(H)+7) H^(-1/8).
    # Modes above H^3 cost <= 96 (3 log(H)+9) / sqrt(H).
    # Both decreasing for log H>150. Use log(2)<1.
    assert Q(20*(230+7),2**28)<Q(1,16)
    assert Q(96*(3*230+9),2**115)<Q(1,16)

def fourier_sample(a,F,L,N):
    from mpmath import mp
    mp.dps=24
    H=mp.mpf(orbit(a,F)[0][-1])
    h=mp.mpf(1.5)**L
    logb=mp.log(1.5)
    z=mp.mpf(0)
    for k in range(1,N+1):
        s=2*mp.pi*1j*k/logb
        y=curvature(lambda x:x**(1+s),H,h,mp.mpf(.5))
        z-=2*mp.re(mp.zeta(s)*y/(s*(s+1)))/logb
    return float(z)
if __name__=='__main__':
    tails()
    for a,F,L in [(6,4,4),(10,7,7),(30,10,10),(8,400,200)]:
        inspect(a,F,L)
