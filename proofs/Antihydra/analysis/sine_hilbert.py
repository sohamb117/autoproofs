"""Midpoint enclosure of the one-sided sine quotient by a rational sum.
No first-failure upper bound on the resulting sum is assumed.
"""
from fractions import Fraction as Q
from math import log
from weighted_energy import orbit
from one_sided_sine import t,beta

# f(v)=1_{[1.5,2)}(v mod 3). E(v)=sum_{0<=j<F} f(t^j v).
# U(v)=integral_0^v E(w) dw. Valid for negative v by floor division.
def primitive(x,F):
    value=Q(0)
    b=Q(1)
    for _ in range(F):
        n,z=divmod(x,3*b)
        value+=n*b/2+min(b/2,max(Q(),z-3*b/2))
        b*=beta
    return value

def bounds():
    # With L(z)=(sqrt(3)/2) sin(pi*(z-3/2)/3)/sin(pi*(z-2)/3),
    # the symmetric sine product gives
    # log|L(z)|-log(sqrt(3)/2) = int_0^infty (f(z-u)-f(z+u)) du/u.
    # The primitive of f-1/6 oscillates by 5/12. Integrating the
    # two translated terms from M to v and then by parts costs at most
    # (5/6) sum beta^j/M, where M >= 32 beta^F.
    tail=Q(5,6)/(beta-1)/32
    # On 2^(q-1) <= u < 2^q, let J=4+2q. Then beta^J > 4u.
    # For j>=J, t^j X = y_(F-j)+r_j, 0<r_j<1, y_(F-j) mod 3 in {0,2}.
    # Only the minus side with trit 2 and r_j<=t^j u can contribute.
    # Such a trit forces r_k/t^k >= beta^j/2 > u for all k>j.
    # Hence both E values are in [0,5+2q]. At u<1/2 both vanish.
    assert beta**4>4 and beta**2>2
    # The midpoint v in a cell of width h satisfies
    # |1/u - 1/v|<=h/u^2 since v>=u/2. The integral of u^-2
    # on this shell is 2^-q. Sum (5+2q) 2^-q = 14.
    err=tail+Q(14,64)
    assert err<Q(3,10)
    # 1/7 < log(2/sqrt(3)) < 1/6 from 2x/(2+x)<log(1+x)<x.
    assert Q(7,50)+Q(1,7)>Q(28,100)
    return err

def diagnostic(a,F):
    Y,K=orbit(a,F)
    X=Y[-1]+Q(1,2)
    r=Q(1,2)
    for j in range(F):
        assert int(X*t**j)==Y[F-j] and Y[F-j]%3 in (0,2)
        assert r==X*t**j%1
        r=(2*r+(Y[F-j-1]&1))/3
    if a==8:
        assert Y[0]==7 and Q(208,27)<=X*t**F<=Q(640,81)
    M=-(-(32*beta**F)//1)
    # Floating point for display only. Each cell mass is rational.
    total=0.
    prev=2*primitive(X,F)-primitive(X-Q(1,2),F)-primitive(X+Q(1,2),F)
    assert prev==0
    for d in range(32,64*M):
        u=Q(d+1,64)
        new=2*primitive(X,F)-primitive(X-u,F)-primitive(X+u,F)
        total+=float(128*(new-prev)/(2*d+1))
        prev=new
    print(a,F,'rational sum approximately',total,
          'log ratio from cells approximately',total-F*log(4/3)/2)
if __name__=='__main__':
    print('error below',float(bounds()))
    for a,f in [(6,4),(10,7),(30,10),(8,4)]:diagnostic(a,f)
