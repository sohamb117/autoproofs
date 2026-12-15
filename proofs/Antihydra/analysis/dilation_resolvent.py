"""Even part of the real zero set of T, with a dyadic Fourier expansion.
At a first failure A_F > 2F/3-13. The opposite estimate for the specific
argument gamma(7)+i*(2/3)^F, for F past the checked range, is unproved.
"""
from fractions import Fraction as Q
from weighted_energy import orbit
t=Q(2,3)
b=1/t

def T(n):
    return (3*n+1)//2

def real_cell(n,j):
    # gamma(n) in [lo,lo+width]. Includes negative integers.
    for _ in range(j):
        n=T(n)
    return n*t**j,t**j

def constants():
    # gamma(n) = n + sum t^k u_k(n)/3. Thus
    # d_m = gamma(2m)-2m-1/3 = sum t^k (2u_k(3m)-1)/9.
    # At z=x+ih use c_m=2m+1/3 and sum |z-c_m|^-2 <= h^-2+pi/(2h).
    # Above h=1 this is below 18/(7h). The cotangent contribution
    # to h*|R(z)| is at most pi*h/(exp(pi*h)-1), with
    # R(z) = i*pi/2 + p.v. sum 1/(z-gamma(2m)).
    # Taylor after the linear term costs <=2/(7h). For the linear
    # term, (2u_k(3m)-1) is anti-periodic by 2^k. A primitive has
    # range width at most 2^k. Summation by parts against (z-c_m)^-2
    # costs <=4*2^k/h^2 (integrate the absolute derivative).
    # Sum over h_j=h*b^j, h>=1. For the k term split at j=2k.
    s0=Q(6,9)/(1-t*t)
    s1=Q(1,9)*(Q(18,7)*2*t/(1-t)**2+4/(1-t)/(1-2*t**3))
    s2=Q(2,7)/(1-t)
    total=s0+s1+s2
    assert total<9 and Q(22,7)+9<13
    # All low heights h=t^j, j>=1. At even n the matching center
    # contributes 1. At odd n the first center to its right is
    # >= t^(d+1) away where d=v2(n+1). The other centers are at
    # distance >= (2/3)*l on the left and 2*l on the right, l>=1.
    assert (Q(9,4)+1)*Q(22,7)**2/6 < 6
    # Under the suffix corridor d<=(j-1)/3 so the right center costs
    # <=t^(4*(j-1)/3). This uses (2/3)^(4/3)<3/5.
    assert t**4<Q(3,5)**3
    top=9+6*t*t/(1-t*t)+Q(5,2)-3*(1-t**4)
    assert top<14
    print('infinite high-height error <=',total,'first-failure upper offset <',top)

def arithmetic(a,F,word):
    Y,K=orbit(a,F)
    assert all(3*k>=i for i,k in enumerate(K[:-1]))
    assert Y[-1]<<F==(a-1)*3**F+sum(((n%2)<<i)*3**(F-1-i) for i,n in enumerate(Y[:-1]))
    x,w=real_cell(a-1,F)
    assert a-1<=x<x+w<=a
    # Extend through F+20 so that the cell evaluations can all use
    # the very same rational center. The candidate height is the
    # limiting gamma(a-1), not an arbitrary point in that cell.
    x0,w0=real_cell(a-1,F+20)
    if a==8:
        assert Q(208,27)<=x0<x0+w0<=Q(640,81)
        assert K[-1]==211 and F==400
    else:
        assert x+w<Q(208,27) or x>Q(640,81)
        assert ''.join(str(y%2) for y in Y[:-1])==word
        assert 3*K[-1]==F-1
    extra=Q(0)
    for i,n in enumerate(Y[:-1]):
        j=F-i
        assert real_cell(n,j+20)==(x0*b**i,w0*b**i)
        if n%2:
            d=((n+1)&-(n+1)).bit_length()-1
            u,v=n,n+1
            for _ in range(d):
                assert u%2 and v==u+1
                u,v=T(u),T(v)
            assert u%2==0 and v==u+1
            if a!=8:
                assert 3*d<=j-1 and 3*(K[F]-K[i])<j
            extra+=min(1,t**(2*(j-1-d)))
    # A_F=-t^F Im sum_{i>=0} b^i R(b^i(gamma(a-1)+i t^F)), i in i*t^F imaginary.
    low=F-K[-1]-Q(22,7)*(1-t**F)-9
    high=F-K[-1]-3*(1-t**F)+9+6*t*t/(1-t*t)+extra
    if a!=8:assert low>Q(2*F,3)-13 and high<Q(2*F+1,3)+14
    else:assert high<Q(2*F,3)-13
    print('seed',a,'F',F,'A enclosed in hundredths',int(100*low//1),int(-((-100*high)//1)))

# q>0 in Z[1/2], m the averaging variable for lambda_(2m).
# For q=r/2^k, remove the continuous tail Fourier factor
# B(q*t^(k+1))=E exp(-pi*i*q*t^(k+1)*(gamma(n)-n)).
# What remains is an average of 2^k roots of unity of order 3^(k+1).
# Compare formal polynomials, not decimal evaluations.
def mul_binomial(p,h,q):
    out=p.copy()
    for j,v in p.items():
        a=(j+h)%q
        out[a]=out.get(a,0)+v
    return out

def residue(q):
    return q.numerator*pow(q.denominator,-1,3)%3

def coeff(q):
    k=q.denominator.bit_length()-1
    assert q.denominator==1<<k
    r=q.numerator
    m=3**(k+1)
    p={0:1}
    for j in range(1,k+1):
        p=mul_binomial(p,(-r*pow(2,-j,m)*3**(j-1))%m,m)
    return p,m

def lift(p,M,N):
    assert not N%M
    return {a*(N//M):v for a,v in p.items()}

def spectrum():
    for k in range(10):
        for r in (1,3,5,7,9,11,17,27):
            q=Q(r,1<<k)
            p,M=coeff(q)
            assert sum(p.values())==1<<k
            e={}
            for m in range(1<<k):
                y=3*m
                for _ in range(k):y=T(y)
                j=(-r*y)%M
                e[j]=e.get(j,0)+1
            assert p==e
            # lambda_(2m+1) has the same conditional residual with
            # one additional root omega^(q mod 3).
            h=residue(q)*(M//3)
            odd={}
            for m in range(1<<k):
                y=3*m+2
                for _ in range(k):y=T(y)
                j=(-r*y)%M
                odd[j]=odd.get(j,0)+1
            assert odd=={(a+h)%M:v for a,v in p.items()}
            pp,N=coeff(b*q)
            assert pp==mul_binomial(lift(p,M,N),residue(q)*(N//3),N)
    # When q is even integral, q*t cancels the leading B factor
    # at b*q after removing exp(-pi*i*q/3)=omega^(q mod 3).
    for q in range(2,60,2):
        assert (-q//2-q)%3==0
    # C(q)=coefficient of the full comb relative to unit density.
    # C(q)=(1+omega^(q mod 3))*C_e(q)/2=C_e(b*q)=C(b*q).
    # Write q=b^j p with j=v3(q), d=1 or -1 = p mod 3.
    # C_e(p)=(1-i*d*sqrt(3))*C(p). After summing dilation weights
    # the coefficient divided by C(q) is 3*b^j-2-i*d*sqrt(3)*b^j.
    for j in range(25):
        assert sum(b**l for l in range(j+1))==3*b**j-2
    print('exact coefficient products and dilation multipliers passed')

if __name__=='__main__':
    constants()
    spectrum()
    for a,F,w in [(6,4,'1000'),(10,7,'1010000'),(30,10,'1001100000'),(8,400,'')]:
        arithmetic(a,F,w)

def cutoff(F):
    # Exact parameters of a finite exponential sum. Resolving this
    # many frequencies by enumeration is not needed for the error proof.
    k=F.bit_length()
    D=4*(20+2*k)
    L=F+D
    h=t**F
    X=(1<<L)/h
    M=-(-(4*L+12)*X//1)
    return L,M

def projection_error():
    # Projection onto period 2^(L+1) is averaging by all integer
    # multiples of that period, in the uniform limit of periodic functions.
    # For i<=L this shifts the unscaled comb index m by multiples
    # of 2^(L-i), preserving the first L-i bits of u(3m).
    # Corresponding zero positions thus differ by at most t^(L-i+1).
    # Spacing >=4/3 implies sum 1/|z-center|^2 <= h^-2+3*pi/(4*h).
    # Cauchy-Schwarz bounds the difference of two Cauchy transforms.
    # With D=L-F and h_i=b^i*t^F, degrees i<F+D/2 cost in total
    #   t*(F+D/2)*t^D + (22/7)*t^(D/2).
    assert t*Q(3,4)*Q(22,7)*t/(1-t)==Q(22,7)
    # For h>=1 the high-height estimate also gives h|R|<=8/sqrt(h).
    # Use the geometric mean in the minimum of the linear error bound.
    assert Q(17,12)**2>2 and Q(13,4)**2>Q(72,7)
    assert Q(2,3)+Q(2,7)+Q(13,4)/9/(1-t*Q(17,12))<8
    # Tail, including the projection of the tail.
    assert Q(5,6)**2>t and 16/(1-Q(5,6))==96
    # k=bit_length(F), F+D/2 <= 45*2^k, (2/3)^2 < 1/2.
    assert t**2<Q(1,2)
    err=45*t*t**80+Q(22,7)*t**40+96*t**20
    assert err<Q(1,32)
    # At q=r/2^L the absolute coefficient of the scaled resolvent
    # after multiplication by h is <= 6*pi*h*r*exp(-pi*r/X),
    # X=2^L/h. For M=ceil((4L+12)X), the omitted sum is below
    # 24*h*exp(-4L-12)*sum r*exp(-r/X) <= 24*h*X^2*exp(-4L-12).
    # Use 2*sinh(1/(2X))>=1/X, h*X^2<=6^L, exp(1)>2.
    assert 6<2**4 and Q(24,2**12)<Q(1,128)
    assert err+Q(1,128)<Q(1,24)
    assert Q(1,3)-9-Q(22,7)-Q(1,24)>-12
    print('projection plus Fourier truncation error below 1/24')
    for F in (4,7,10,400):
        L,M=cutoff(F)
        print('F',F,'L',L,'bits of final mode',M.bit_length())

def mode(q,mp,tailbits):
    # Approximate the coefficient with the Poisson exponential and
    # -i*pi stripped off. The infinite real product B is truncated
    # only here, for local comparisons of algebraic formulae.
    k=q.denominator.bit_length()-1
    M=3**(k+1);r=q.numerator
    def phase(j,m):
        return mp.exp(-2*mp.pi*mp.j*(j%m)/m)
    E=mp.mpc(1)
    for j in range(1,k+1):
        E*=(1+phase(r*pow(2,-j,M)*3**(j-1),M))/2
    for j in range(tailbits):
        E*=(1+phase(r*(1<<j),3**(k+j+2)))/2
    C=E*(1+phase(-residue(q),3))/2
    d=0
    while not r%3:
        r//=3
        d+=1
    e=residue(Q(r<<d,1<<k)) # p = q*(2/3)^d, including 2^d
    assert e in (1,2)
    v=mp.mpf(3)**d/2**d
    return C*(3*v-2-mp.j*(1 if e==1 else -1)*mp.sqrt(3)*v),E

def mode_checks():
    from mpmath import mp
    mp.dps=70
    for q in (Q(1,2),Q(21,32),Q(3,2),Q(18),Q(27,16),Q(81,4),Q(54)):
        A,E=mode(q,mp,400)
        direct=0
        i=0
        while q.numerator%3**i==0:
            direct+=mp.mpf(3)**i/2**i*mode(q*t**i,mp,400)[1]
            i+=1
        assert abs(A-direct)<mp.mpf('1e-58')
    print('dilated mode comparisons passed')

if __name__=='__main__':
    projection_error()
    mode_checks()

def height_window():
    # g = 16 times convolution of two rectangle indicators,
    # half widths 5/32 and 1/32, centered at 125/16 after convolution.
    # Values of gamma(7+2^(J+1)*a)-2^(J+1)*a, every integer a,
    # lie on its plateau by 39<=beta^4*gamma(7)<=40. For n!=7
    # the shifted gamma(n+2^(J+1)*a) is off its support, except
    # possibly at an endpoint where the window is zero.
    xc=Q(125,16)
    assert 7<xc-Q(3,16)<xc-Q(1,8)<39*t**4<40*t**4<xc+Q(1,8)<xc+Q(3,16)==8
    # Normalize Fourier transform by integrating exp(-pi*i*q*x).
    # |g_hat|<=min(1,7/q^2) from the two sinc factors.
    assert Q(5,16)*32**2/5/(Q(31,10)**2)<7
    # G_J(q) = sum_{d in Z} conj(C(q+d/2^J))*g_hat(d/2^J).
    # This is integration of exp(pi*i*q*x)*g(x) against the average
    # of the translates of the full comb by multiples of 2^(J+1).
    # By reflection C(-q)=C(q). For q=r/2^L, J=12L, this gives
    # |G_J(q)-exp(pi*i*q*gamma(7))|<=pi*q*t^(J+1).
    # Sum of absolute window coefficients <=17*2^J.
    # Truncating d at 2^(3J) loses <=14*2^(-J).
    # For p=q+d/2^J with those d, |p|<=2^(2J+1). Using only
    # 12J factors of B at input p*t^(J+1) loses <=8*4^J*t^(13J)
    # per C. Same uniform precision for C(q) calculated at resolution L.
    assert 4*t**12<Q(1,16)
    # The finite product for C(q) at resolution L has argument
    # q*t^(L+1), and retaining 12J factors gives the stated bound too.
    # For the combined product C(q)*G_J(q), use |C_approx|<=1,
    # |G_J(q)|<=1 before truncation. X<=3^L, q<=M<=
    # (4L+13)*3^L<=6^L for L>=80. Total error per mode at most
    # 4*6^L*t^(12L) + 14*2^(-12L)+ 144*8^(-12L).
    # Outer weight sum <=24*h*X^2<=24*6^L, using sum r exp(-r/X).
    assert 4*80+13<2**80
    assert 36*t**12<Q(1,3)
    assert 24*(4*Q(1,3)**80+14*Q(6,2**12)**80+144*Q(6,8**12)**80)<Q(1,256)
    assert Q(1,24)+Q(1,256)<Q(1,20)
    assert Q(1,3)-9-Q(22,7)-Q(1,20)>-12
    print('window plus mode truncation: absolute error below 1/20')

def full_coefficient(mp,r,k,N):
    # C(r/2^k), indices may have a common factor. Only the final
    # infinite product is shortened. Return complex exponential form
    # to keep the tail approximation independent of sign conventions.
    m=3**(k+1)
    prod=mp.mpc(1)
    for j in range(1,k+2):
        a=(r*pow(2,-j,m)*3**(j-1))%m
        prod*=(1+mp.exp(-2*mp.pi*mp.j*a/m))/2
    for j in range(N):
        a=(r<<j)%(3**(k+2+j))
        prod*=(1+mp.exp(-2*mp.pi*mp.j*a/3**(k+2+j)))/2
    return prod

def chi3free(r):
    # Completely multiplicative extension of chi_3 on the units,
    # assigning -1 at 3. Also -1 at 2 on the units.
    j=0
    while not r%3:
        r//=3
        j+=1
    return j,(-1)**j*(1 if r%3==1 else -1)

def window_hat(mp,d,J):
    x=mp.pi*d/(1<<J)
    return mp.mpf(5)/16*mp.exp(-mp.j*x*125/16)*mp.sinc(x*5/32)*mp.sinc(x/32)

def bilinear_entry(mp,F,r,d):
    # Sum the following over 1<=r<=M, |d|<=2^(3J) for the finite
    # quantity S_F. No orbit or seed trajectory is used in the sum.
    L,M=cutoff(F)
    J=12*L
    j,sign=chi3free(r)
    h=mp.power(mp.mpf(2)/3,F)
    v=mp.power(mp.mpf(3)/2,j)
    factor=3*v-2-mp.j*mp.sqrt(3)*(-1)**L*sign*v
    u=full_coefficient(mp,r,L,12*J)
    w=full_coefficient(mp,(r<<(J-L))+d,J,12*J)
    return mp.pi*h*mp.exp(-mp.pi*h*r/(1<<L))*mp.re(factor*u*mp.conj(w)*window_hat(mp,d,J))

def window_products():
    # Independent check of the real-comb frequency formula at unreduced
    # denominators and of the phase contributed by the height window.
    from mpmath import mp
    mp.dps=50
    for r in (-27,-10,0,3,34,91):
        for k in (3,6):
            m=3**(k+1)
            v=mp.mpc(0)
            for a in range(1<<(k+1)):
                n=a
                for _ in range(k+1):n=T(n)
                v+=mp.exp(-2*mp.pi*mp.j*((r*n)%m)/m)
            assert abs(v/(1<<(k+1))-full_coefficient(mp,r,k,0))<mp.mpf('1e-40')
            if r>0:
                j,c=chi3free(r)
                p=Q(r,1<<k)*t**j
                assert (c*(-1)**k-residue(p))%3==0
    # Finite example of window inversion for the periodized approximant
    # whose position for n=7 equals t^4*T^4(7). No tail product here.
    J=3;q=Q(3,4)
    D=8192
    vals=[full_coefficient(mp,k,J,0) for k in range(3**(J+1))]
    W=sum(mp.conj(vals[(d+6)%81])*window_hat(mp,d,J) for d in range(-D,D+1))
    theta=q*39*t**4
    assert abs(W-mp.exp(mp.pi*mp.j*theta.numerator/theta.denominator))<=14*4**J/mp.mpf(D)
    print('height window and unreduced products passed')

if __name__=='__main__':
    height_window()
    window_products()
