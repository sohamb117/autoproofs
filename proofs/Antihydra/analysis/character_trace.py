"""Effective band estimates for a complex trace at the phase fixed by y_0=7.
No bound on the oscillatory middle band is assumed in these estimates.
"""
from gap_cauchy import lo,hi,Q,P,p,t,beta,A,ell,top,rate,exp_pair,orbit
from math import factorial

# a=log(beta), c=pi/3, tau_k=2*pi*k/a, w_n=log(t^n/2-i xi_8)
# f(z)=log sin(pi(1/3-z/2))/sin(pi(1/3+z/2)), with -pi<Im f<0.
# g(y)=c+f(iy)/i=sqrt(3) sum chi_3(l) exp(-pi*l*y)/l.
# B(w)=c*w/a + sum_{j in Z} [g(exp(w)*beta^j) - c 1_{j<0}].
# This is holomorphic and a-periodic on |Im w|<pi/2.
# Differentiate, then unfold one real period. The k != 0 coefficient is
# sqrt(3) Gamma(-i tau_k) pi^(i tau_k) L(1-i tau_k,chi_3)/a.
# Indeed int_0^infty g'(x) x^s dx= -sqrt(3) pi^(-s) Gamma(1+s) L(1+s,chi_3)
# first for Re s>0, then for Re s>-1 as g'(x) is bounded at zero.

def parameters(m,n):
    assert 32<=m<n
    from math import isqrt
    J=isqrt(isqrt(int(beta**m)))
    v=8*(n+1)*beta**n
    M=-(-v.numerator//v.denominator)
    return J,M

def constants():
    # log beta between .4 and 5/12.
    l=Q(2,5);h=Q(5,12)
    assert exp_pair(l)[1]<beta<exp_pair(h)[0]
    assert 2*p/h>15 and 2*P/l<16
    # at lambda in [lo,hi], j=-1,...,-6 avoid both sets of singularities.
    assert 7<lo<hi<8
    for j in range(1,7):
        for k in range(-1,5):
            for sign in (1,-1):
                v=2*k+sign*t
                assert v+Q(1,128)<lo*t**j or v-Q(1,128)>hi*t**j
    assert hi*t**7<t-Q(1,128)
    # |cot(x+iy)|<=1/|sin x|. Thus |f'|<=128 pi on all lower rays.
    # |w_n-w_m|<=t^m/14 and c/a<3.
    lower=(128*P*A*t/(1-t)+Q(3,14))*t**32
    assert lower<Q(1,1000)
    # Gamma modulus via |Gamma(i tau)|^2 = pi/(tau sinh(pi tau)).
    # L at 1-i tau: sum absolutely to ceil(tau), bound the remainder by
    # (1+tau)/ceil(tau) using partial sums of chi_3 on intervals <=1.
    assert P*3*3/(15*l*l)<16
    assert (1+2*p*15)>3
    assert 1+3+Q(16,15)<6 and exp_pair(Q(1))[0]**3>17
    # (6+log k)/sqrt(k) <=6 for k>=1. Each term is bounded in
    # modulus by 24 exp(-k*t^n/2), since pi/2+Im w_n>t^n/17.
    assert Q(1,16)/(1+Q(1,14)**2)>Q(1,17) and Q(15,17)>Q(1,2)
    # low modes |k|<floor(beta^(m/4)), using the derivative in w.
    small=2*24*Q(16,14)*t**16
    # high modes |k|>ceil(8(n+1) beta^n): bound by
    # 384 beta^n exp(-4(n+1)). Use exp(4)>50, n>=4.
    assert exp_pair(Q(1))[0]**4>50
    big=384*beta**4/50**5
    assert lower+small+big<Q(1,10)

    # For 0<=i<n use s=s_{i+1}=r+i v in the notation of gap_cauchy,
    # v=t^(n-i-1)/2. At a zero the negative argument of the ratio
    # is at most min(pi/2, v/(1-r)) + v/(1+r).
    # This uses atan(cot(a)*tanh(b)) <= b/a for 0<a<=pi/2,
    # while if a>pi/2 the denominator contribution is nonpositive.
    # At a hit apply the same estimate with r replaced by 1-r.
    # In reverse order the first occurrence of each bit costs pi/2.
    # At the k-th repeat of a zero (k>=1), 1-r >= t^(j-1-l)/3
    # if the previous zero was at reverse index l<j. Hence v/(1-r)
    # <= 3 A t^(l+1) <= 3 A t^k. Same for hits, with r in place of 1-r.
    arg=P+2*3*A*t/(1-t)+A/(1-t)
    assert arg==P+Q(15,2)
    # The tail of each completed trace costs <1 by gap_cauchy.
    real_error=arg+2+Q(1,10)
    neg_imag_error=9+Q(1,10)
    # Necessary inequalities on the band B(w_n)-B(w_m), r=n-m:
    # Re > pi*r/3 - 12.75 and -Im > 0.0999*r - 9.1.
    assert real_error<Q(51,4)
    # Projection onto (21,-2)/sqrt(445).
    assert (7*p+2*rate)**2>445*Q(10519,10000)**2
    assert (21*real_error+2*neg_imag_error)**2<445*Q(68,5)**2
    # An upper bound <= 1.051*r + C would force r < (13.6+C)/.0009.
    print('external and cutoff error <',float(lower+small+big),
          'real loss <',float(real_error),'negative imaginary loss <=',float(neg_imag_error))

def controls():
    for a,f,H in [(6,4,27),(10,7,162),(30,10,1701)]:
        assert f<32 and (H*t**f>hi or (H+1)*t**f<lo)
    Y,K=orbit(8,400)
    n,m=400,32
    assert Y[0]==7 and lo<=Y[n]*t**n<(Y[n]+1)*t**n<=hi
    r=n-m;k=K[n]-K[m]
    # For the upper comparison, the same initial phase term contributes
    # at most log(73/8)<12/5, and the truncation costs <1/10.
    upper=(r-k)*top-k*ell+Q(8945,1000)+Q(12,5)+Q(1,10)
    needed=rate*r-Q(91,10)
    assert upper<needed
    print('ordinary band negative imaginary part <',float(upper),
          'failure needs >',float(needed))

def mode(k,w):
    # Floating evaluation for sign diagnostics only.
    import mpmath as mp
    b=mp.log(1.5)
    v=-2*mp.pi*mp.j*k/b
    return mp.sqrt(3)/b*mp.gamma(v)*mp.pi**(-v)*mp.dirichlet(1+v,[0,1,-1])*mp.exp(-v*w)

def sign_check():
    # Check coefficients at an interior pair of arguments by independent
    # evaluation of the periodized real-ray function. No orbit simulation.
    import mpmath as mp
    mp.mp.dps=40
    a=mp.log(1.5)
    c=mp.pi/3
    def B(w):
        S=c*w/a
        for j in range(-230,12):
            z=mp.j*mp.exp(w+j*a)
            f=mp.log(mp.sin(c-mp.pi*z/2)/mp.sin(c+mp.pi*z/2))
            S+=f/mp.j+(c if j>=0 else 0)
        return S
    u=mp.log(mp.mpc('0.7','-1'));v=mp.log(mp.mpc('0.9','-1'))
    test=sum(mode(k,u)-mode(k,v) for i in range(1,10) for k in [i,-i])
    print('interior Fourier sign check, absolute difference',mp.nstr(abs(B(u)-B(v)-test),6))

if __name__=='__main__':
    constants()
    controls()
    sign_check()

def collision_check():
    # The first 2,684,354,560 steps have K=1,342,169,908 (signed_carry.log).
    # For n beyond that run K can only increase. No extension is needed.
    r0=3*1342169908+1-32
    assert r0==4026509693
    # Explicit sufficient comparisons. Neither estimate on the character
    # sum is assumed. The squared comparison has leading term (pi/3)^2.
    slope=Q(10519,10000)
    err=Q(68,5)
    assert (slope-Q(1051,1000))*r0>err+3500000
    assert (slope*slope-(P/3)**2)*r0>2*slope*err+39000000
    # For an arbitrary prefix the same argument estimates either side of
    # the real part. The imaginary deviation is where the corridor enters.
    assert P+Q(15,2)+2+Q(1,10)<Q(51,4)
    print('necessary squared excess above the real trend exceeds 39000000 r')
if __name__=='__main__':collision_check()

def logarithmic_comparison():
    # More flexible sufficient test than a constant times r.
    # r/log r is increasing above e and log(r0)<23.
    r0=4026509693
    assert exp_pair(Q(1))[0]**23>r0
    a=Q(10519,10000);b=Q(68,5)
    assert (a*a-(P/3)**2)*r0>2*a*b+1500000*23
if __name__=='__main__':logarithmic_comparison()
