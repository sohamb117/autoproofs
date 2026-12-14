"""Exact checks for the determinant estimate in HeightFactor.md."""
from fractions import Fraction as R
from math import comb
from sympy import Poly, Symbol, Matrix, discriminant

def constants():
    c=R('.6214')
    a=R('.0095')
    f=156000
    assert R('1.01')*f<3**11
    assert 3**6309<2**10000
    assert c+(a+R(2,f))/2+(2*c+a)*11/(2*a*f)<R('.6309')

def v2(y):
    return (y & -y).bit_length()-1

def test():
    x=Symbol('x')
    W=14
    y=7
    E=0
    for n in range(1,40):
        if y%2:
            W+=x**n
            E+=1
        y=(3*y+1)//2
        L=n+1+v2(y)
        B=Poly(W,x)
        assert B.eval(R(2,3))==2*y*R(2,3)**n
        [(A,j)]=[(A,j) for A,j in B.factor_list()[1] if int(A.nth(0))%2==0]
        d=A.degree()
        assert j==1 and discriminant(A)!=0
        T=abs(int(3**d*A.eval(R(2,3))))
        assert v2(T)==L
        v=T//2**L
        assert v%3 and y%v==0
        for m in (1,3,5):
            assert T**(2*m)<=3**(2*d*m+m*(m+1))*(d+m)**d*(196+E)**(d+m-1)
    for d in range(1,7):
        roots=list(range(1,d+1))
        for m in range(1,6):
            t=R(2,3)
            rows=[[z**j for j in range(d+m)] for z in roots]
            rows+=[[comb(j,r)*t**(j-r) if j>=r else 0 for j in range(d+m)] for r in range(m)]
            det=R(1)
            for z in roots:
                det*=(t-z)**m
                for a in roots:
                    if a<z:det*=z-a
            assert Matrix(rows).det()==det
if __name__=='__main__':
    constants()
    test()
    print("Constants, sample factor valuations and determinant identities passed.")
