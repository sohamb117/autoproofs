"""Exact local checks for denominator.md. Coefficients are in ascending order."""
from fractions import Fraction as F
from math import comb
from math import factorial

def val(x,p):
    assert x
    n,d=abs(x.numerator),x.denominator
    z=0
    while n%p==0:n//=p;z+=1
    while d%p==0:d//=p;z-=1
    return z

def shift(h,y):
    return [sum(h[k]*comb(k,l)*y**(k-l) for k in range(l,len(h)))
            for l in range(len(h))]

def product(f,g):
    h=[0]*(len(f)+len(g)-1)
    for k,x in enumerate(f):
        for l,y in enumerate(g):h[k+l]+=x*y
    return h

def minval(h,p):
    return min(val(x,p) for x in h if x)

def weight(h,p,r):
    return min(val(x,p)+k*r for k,x in enumerate(h) if x)

def poly_tests():
    n=0
    for s in range(2,7):
        for d in range(1,7):
            for ell in range(s):
                for i in (3,8,14):
                    for r in (s*i,(s+1)*i):
                        x=2**i
                        # T=Y-X^s. Q(T) has weighted valuation d*r.
                        t=3*2**r
                        q=[2**((d-l)*r) for l in range(d+1)]
                        h=[(2*l+1)*2**max(0,(d-l)*r+ell*i) for l in range(d+3)]
                        assert weight(q,2,r)==d*r
                        assert weight(h,2,r)==d*r+ell*i
                        bpow=[comb(s,l)*(x**s-x)**(s-l) for l in range(s+1)]
                        p=product(bpow,h)
                        for l,c in enumerate(product([x**s,1],q)):
                            p[l]+=x**ell*c
                        assert val(shift(p,t)[d+1],2)==ell*i
                        for f in (p,q,h):
                            assert weight(shift(f,t),2,r)==weight(f,2,r)
                        n+=1
    print(n,'coefficient cases')

def three_tests():
    n=0
    for s in range(2,7):
        for I in (2,5,12):
            for L in (I,s*I-1,s*I):
                for d in range(1,7):
                    x=F(1,3**I)
                    t=F(2,3**L)
                    for ell in range(s):
                        # At this weight every term a*T^l has v2(a)+l*r>=d*r+ell*i.
                        f=[x**max(0,(d-l)*s+ell) for l in range(d+3)]
                        assert weight(shift(f,t),3,-L)==weight(f,3,-L)
                        assert -weight(f,3,-L)>=d*L+F(ell*L,s)
                        n+=1
    print(n,'3-adic weight cases')

def contacts():
    n=0
    for p in (5,7,11):
        for d in range(1,9):
            for f in (1,3,9,13):
                for e in (1,2,7):
                    # Q=(Y-1)^d+X-1, resultant supported at X=1.
                    x=1+p**f
                    y=1+p**e
                    q=[x-1]+[0]*(d-1)+[1]
                    jets=shift(q,y-1)
                    # Use actual derivatives, including factorials for small p.
                    for l in range(1,d+1):
                        jets[l]*=factorial(l)
                    diffs=[val(u,p)-val(v,p) for u,v in zip(jets,jets[1:])]
                    assert sum(diffs)==val(jets[0],p)-val(jets[-1],p)
                    if p>d:
                        assert d*(f+max(diffs)-1)>=val(jets[0],p)
                    n+=1
    print(n,'contact cases')
if __name__=='__main__':
    poly_tests();three_tests();contacts()
