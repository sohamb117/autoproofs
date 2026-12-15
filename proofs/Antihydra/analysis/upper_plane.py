"""Exact constant checks for a fixed-phase vertical estimate and a smooth estimate.
W(z) = prod_{i>=0}(1+exp(pi*i*(1/3+beta^i z))) in the upper half plane.
This file does not assume the missing pointwise upper estimate.
"""
from fractions import Fraction as Q
from math import prod, factorial
from one_sided_sine import p,P,t,beta
from weighted_energy import orbit

def constants():
    # Rational floor from one_sided_sine.hit_cost: factor > 0.46113.
    b=Q(461,1000)
    # [sqrt(3)/2 * b^(1/3)]^384 > [t^(127/128)]^384
    assert Q(3,4)**192*b**128>t**381
    # H(r)=prod sin((1-t^j r)*pi/3)/sin(pi/3).
    # H(1/2)>=prod (1-t^j/2), H(r_F)<=1.
    assert prod(1-t**j/2 for j in range(6))*(1-3*t**6/2)>Q(1,8)
    # Translate X=y_F+1/2 to lambda beta^F+i, by w+i, |w|<=1/2.
    # |sin a| <= |sin(a-v w)| + v |w| <= sqrt(5)/2 |sin(a-v w-i v)|.
    # Here v=pi t^j/3. The logarithmic drop is <=1/8 and
    # <= sqrt(5)/4 * v/|sin a|, since sinh v>=v.
    assert Q(5,4)<Q(9,8)**2 and Q(5,16)*(P/3)**2<Q(3,4)
    # At hits |sin a|>=sqrt(3)/2. At the k-th zero (zero based),
    # t^j/(1-r_j)<=3 t^k, from the preceding zero at index >= k-1.
    # Sum min(1/8,t^j) on hits, min(1/8,3t^k) on zeros.
    drop=2*8*Q(1,8)+4*3*t**8
    assert drop<Q(5,2)
    # The product after F has modulus >= 1-sum exp(-pi beta^j)>1/2.
    assert 1/(1+p)/(1-1/(1+p/2))<Q(1,2)
    # exp(-drop-pi)/16 > exp(-9).
    assert sum((9-Q(5,2)-P)**n/factorial(n) for n in range(9))>16
    # Two integrations by parts on a compactly supported C^2 test f.
    # With largest chosen index j, frequency >= pi*beta^j,
    # and the sum of moduli of the coefficients is <=2^j.
    # Hence |int f W| <= ||f||_1 + 9/pi^2 ||f''||_1.
    assert 2*t*t==Q(8,9) and 1/(1-2*t*t)==9
    # If |W| <= 2^B (4/3)^F along the ray for F>=M,
    # a first failure there must satisfy F<320*(9+7B/10).
    assert 1+Q(7,10)+Q(7,10)**2/2+Q(7,10)**3/6>2
    assert Q(2,5)*320==128

def phase(seed,n):
    # Hypothesis-free diagnostic for the controls and one ordinary prefix.
    # Real phase enclosure by continuing the individual small sample exactly.
    from mpmath import mp
    mp.dps=55
    Y,K=orbit(seed,n+120)
    H=Y[n]
    assert min(3*K[j]-j for j in range(n))>=0
    assert (H<<n)==(seed-1)*3**n+sum(((x%2)<<j)*3**(n-1-j) for j,x in enumerate(Y[:n]))
    a=Y[n+120]*t**(n+120)
    if seed==8:
        assert Q(208,27)<=a<a+t**(n+120)<=Q(640,81)
    else:
        assert a+t**(n+120)<Q(208,27) or a>Q(640,81)
    # Work at rational angles modulo two before conversion to floating point.
    def real(z):return mp.mpf(z.numerator)/z.denominator
    v=mp.mpf(0)
    for j in range(n+12):
        arg=real((Q(1,3)+a*beta**j)%2)
        v+=mp.log(abs(1+mp.exp(mp.pi*(mp.j*arg-real(t**(n-j))))))
    threshold=n*mp.log(2*t.numerator/t.denominator)+n*mp.log(mp.mpf(3)/2)/128-9
    print(seed,n,'credit',3*K[n]-n,'log modulus estimate',mp.nstr(v,12),
          'failure threshold',mp.nstr(threshold,12))

if __name__=='__main__':
    constants()
    for a,n in [(6,4),(10,7),(30,10),(8,400)]:phase(a,n)
