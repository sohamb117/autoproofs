"""Check the six-run sharpness examples without factoring g."""
from math import gcd

def check(m):
    g=3**m+2**m
    B=10*m
    M=2**(27*m+4)
    A=3**(B+3)
    cuts=[0,3,4,7*m+4,8*m+4,10*m+3,27*m+7]
    D=sum((-1)**j * 2**(s-3)*3**(B+3-s) for j,s in enumerate(cuts[1:-1]))
    D0,rem=divmod(D,g*g)
    assert not rem and D0>0 and gcd(g,42)==1
    h0=(D0*pow(A,-1,M))%M
    h0+=M*((pow(8*g*g,-1,7)-h0)*pow(M,-1,7)%7)
    h=h0
    while gcd(h,D0)>1:
        h+=7*M
    l,rem=divmod(A*h-D0,M)
    u,v=g*g*h,g*g*l
    H=A*u
    assert not rem and l>0 and gcd(u,v)==g*g
    assert H-M*v==D
    x=8*u
    assert (x-8)%(7*128)==0
    score=0
    for j,(a,b) in enumerate(zip(cuts,cuts[1:])):
        bit=j%2
        q,rem=divmod(x-bit,2**(b-a))
        assert not rem
        x=bit+3**(b-a)*q
        score+=(2-3*bit)*(b-a)
        assert score>=0 if j<5 else score==-1
    assert x-1==3**(17*m+4)*v
    # ratio >= P(G)^.51 * (M/(6h))^1.01 / H^.01
    # and P(G) >= g. Use integer powers to avoid rounding.
    if m>=40:
        assert g**51*M**101 > H*(6*h)**101
    return (h-h0)//(7*M)

if __name__=='__main__':
    ts=[check(m) for m in range(2,402,2)]
    print(len(ts),'six-run tests,',sum(t>0 for t in ts),'required a shift; largest shift',max(ts))
    print('181 strict ratio certificates for even m from 40 to 400')
