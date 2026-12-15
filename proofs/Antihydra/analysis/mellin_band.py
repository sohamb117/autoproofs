"""Numerical constants and rational secant tests for a zeta band at fixed xi_a.
The missing upper estimate on the middle band is not assumed in these tests.
"""
from fractions import Fraction as Q
from mellin_interval import int_D, curvature, trend_bounds, remainder, log_bounds, t, b
from weighted_energy import orbit

def ceiling(x):return -(-x.numerator//x.denominator)

def parameters(F,L):
    H0=b**F
    return max(1,int(b**(F-L)/F**4)),ceiling(F**4*H0)

def multiplier(k,J,M):
    if not 0<k<M:return Q(0)
    return (1-Q(k,M))*(min(Q(1),max(Q(0),Q(k,J)-1)) if J>1 else 1)

def spectral_factor(k,F,L,xi):
    """One pair of Fourier modes. Floating point, not used in the certificate.
    xi is the contact point in [208/27,640/81]. Use high precision for xi.
    """
    import mpmath as mp
    J,M=parameters(F,L)
    w=multiplier(k,J,M)
    if not w:return 0
    with mp.workdps(max(mp.mp.dps,F//3+60)):
        x=mp.mpf(xi)
        beta=mp.mpf(1.5)
        h=beta**(L-F)
        d=beta**(-F)/2
        s=2*mp.pi*1j*k/mp.log(beta)
        c=curvature(lambda v:v**(1+s),x,h,d)
        return -2*w.numerator*mp.re(mp.zeta(s)*c/(s*(1+s)))/(w.denominator*mp.log(beta))

def arithmetic(F,L):
    assert F>=400 and 4<=L<=F
    c0,c1=log_bounds(b)
    assert Q(2,5)<c0 and c1<Q(41,100)
    assert 2*Q(22,7)/16<Q(1,2)
    # For M=ceil(F^4 beta^F), log M <= F. At F=400 use
    # log(2)<1, log(400)<6 via lower Taylor bound on exp(6).
    from math import factorial
    assert sum(Q(6**k,factorial(k)) for k in range(18))>400
    assert 1+4*6+400*Q(41,100)<400 and Q(4,400)+Q(41,100)<1
    J,M=parameters(F,L)
    assert M<=2*F**4*b**F
    # Bound the sup norm of the derivative of the Fejer approximation
    # using step 1/(8M), Bernstein's inequality and the modulus below.
    assert 16*400**4*t**400<1 and (Q(401,400)**4*t)<1
    assert 8*M*t**(2*F)<1
    assert (4+Q(F,2)+1)*2<2*F
    # On -1/2<=y<=3/2, x=beta^y belongs to [2/3,9/4].
    # Lipschitz bound for the truncated periodic function (m terms).
    assert c1*(3*Q(9,4)+Q(3,8)*Q(3,2))+Q(1,2)<4
    assert c1/2<Q(1,4) and Q(3,8)*Q(3,2)<1
    # M terms of the Fejer mean, m=2F terms for the modulus.
    err=(4+Q(F,2))*Q(1+2*F,4*M)+t**(2*F)
    assert err<=t**F/F**2+t**(2*F)
    assert 54*b**F*err<Q(1,64)
    # Q is the low-frequency part, smoothed by 2K_{2J}-K_J.
    # |Q'|<=6F, |Q''|<=24pi JF, x>=6.
    assert (Q(6,1)/c0+24*Q(22,7)/c0**2)/6<100
    if J>1:
        assert 100*J*F*t**(F-L)<=Q(100,F**3)<Q(1,64)
    # If the raw cutoff is below 2 we may omit the low-frequency filter.
    assert Q(1,4)+1+2+Q(1,2)+Q(3,8)*(2+t**4)-Q(1,3)<Q(17,4)
    return J,M

def test(a,F,L):
    Y,K=orbit(a,F+128)
    H=Y[F]
    X=Y[-1]*t**128
    h=b**L;d=Q(1,2)
    assert H<=X<X+t**128<=H+1
    if a==8:
        assert Y[0]==7 and 39*t**4<=X*t**F<40*t**4
        assert [int(x*t**i) for i in range(1,7) for x in (39*t**4,40*t**4)]==[5,5,3,3,2,2,1,1,1,1,0,0]
    assert 4<=L<=F and X-h>0
    v=curvature(int_D,X,h,d)
    lo,hi=trend_bounds(X,h,d)
    c=curvature(remainder,X,h,d)
    # Moving X by t^128 moves each argument by the same amount.
    # J'<= 2x can be sharpened to F+2(a+1) on the three short intervals:
    # each of the first F terms contributes <1, and x*t^F <= a+1.
    shift=t**128
    assert (X+d+shift)*t**F<=a+1
    # derivative of x/2 log_beta x bounded by F+20 for these a.
    assert a<=30 and a+1<b**9
    # 64 terms of R have Lipschitz constant <=32.
    err=2*(F+2*(a+1)+F+20+32)*shift*(1/h+1/d)+Q(3,8)*t**64*(1/h+1/d)
    low=v-hi-c-err
    high=v-lo-c+err
    assert high-low<Q(1,10**9)
    target=Q(L,6)-Q(17,4)
    if F==3*K[F]+1:
        assert all(3*K[i]>=i for i in range(F))
        assert low>target
    if a==8 and F>=400 and L==200:
        assert high+Q(1,32)<target-Q(1,32)
    print(a,F,L,'fixed-phase real curvature',round(float(low),7),'necessary lower',round(float(target),7))

if __name__=='__main__':
    for a,F,L in [(6,4,4),(10,7,7),(30,10,10),(8,400,200)]:
        if F>=400:arithmetic(F,L)
        test(a,F,L)
