"""Rational constant checks and sample valuation checks for HitFactor.md."""
from fractions import Fraction as Q
from math import comb
import sympy as sp

def bounds_log(x,terms=30):
    z=Q(x-1,x+1)
    assert 0<z<1
    p=sum(2*z**(2*i+1)/(2*i+1) for i in range(terms))
    return p,p+2*z**(2*terms+1)/(1-z*z)

def lower_pi():
    # pi/4 = atan(1/2) + atan(1/3) and alternating lower truncations
    return 4*sum((-1)**i*Q(1,x**(2*i+1)*(2*i+1)) for x in (2,3) for i in range(16))

def upper_J(a):
    z=sum(comb(2*i,i)*a**(2*i+1)/(16**i*(2*i+1)**2) for i in range(10))
    return z/lower_pi()+Q(2,3)*Q(1,9)**10*Q(9,8)

def constants():
    l2,u2=bounds_log(2)
    l3,u3=bounds_log(3)
    C=Q('.000196')
    k=52000
    assert bounds_log(Q(k+21,2*2**14))[1]+14*u2<C*k
    a,b=Q('.21356'),Q('.09443')
    assert upper_J(Q(2,3))<a and upper_J(Q(8,27))<b
    assert 3*l2-a-C>3*u3*Q('.5660')
    assert 3*l2-b-C>3*u3*Q('.6022')
    assert (a-b)/2<3*l3*Q('.0181')

def valuation(x,p):
    x=abs(int(x))
    assert x
    s=0
    while x%p==0:
        s+=1
        x//=p
    return s

def slopes(poly,p):
    hull=[]
    for i,a in enumerate(reversed(poly.all_coeffs())):
        if a==0: continue
        y=valuation(a,p)
        while len(hull)>=2:
            (k,w),(j,v)=hull[-2:]
            if (y-v)*(j-k)>(v-w)*(i-j):break
            hull.pop()
        hull.append((i,y))
    return [Q(y-v,i-j) for (j,v),(i,y) in zip(hull,hull[1:]) for _ in range(i-j)]

def test():
    x=sp.Symbol('x')
    y=7
    s=[]
    for F in range(1,80):
        if y%2:s.append(F-1)
        y=(3*y+1)//2
        if len(s)<2:continue
        S=s[-1]
        P=sp.Poly(11*3**S+sum(2**(k-1)*3**(S-k)*x**i for i,k in enumerate(s) if i),x)
        V=F-1+valuation(y,2)
        assert int(P.eval(1))*3**(F-S-1)==2**(F-1)*y
        factors=P.factor_list()[1]
        [(A,m)]=[(a,m) for a,m in factors if a.eval(1)%2==0]
        assert m==1 and valuation(A.eval(1),2)==V
        for p in (2,3):
            assert slopes(P,p)==sorted(t for a,m in factors for _ in range(m) for t in slopes(a,p))
        assert slopes(A,2).count(0)==1
        assert valuation(A.nth(0),3)<=3*A.degree()

if __name__=='__main__':
    constants()
    test()
    print('Hit polynomial constants, exact evaluations and valuation slopes passed.')
