"""Exact parameter checks and 2-adic test cases for GapLift.md."""
from fractions import Fraction as Q
from random import Random
from sympy import Poly, Symbol

def constants():
    f=52000
    assert 3**200 < 2**317
    assert 27**100 < 19**100*2**51
    assert 88+27*(1+35*2**30)<2**41
    assert f+1 < 2**16
    c=Q('.625')
    x=Q('.052')
    assert c*3*Q('1.585')+(c*16+(c+x)*98)/(2*x*f)+Q('.51')*(x+Q(2,f))/2<3

def v2(n):
    n=abs(int(n))
    assert n
    return (n&-n).bit_length()-1

def test():
    rng=Random(8)
    X=Symbol('X')
    for f in (8,19,39,60):
        y=7
        s=[]
        for i in range(f):
            if y%2:s.append(i)
            y=(3*y+1)//2
        s.append(f)
        V=f-1+v2(y)
        prec=V+f+5
        points=[]
        for trial in range(6):
            a=[0]+[rng.randrange(1<<min(s[i+1]-s[i],30)) if trial and i>=trial-1 else 0 for i in range(1,len(s)-1)]
            P=88
            for i in range(1,len(s)-1):
                p=(s[i]+2)//3
                b=3*p-s[i]
                P+=int(4*Q(3,2)**b)*X**p*(1+a[i]*(27*X-8))
            L=Poly(P,X)
            R=Poly(P.subs(X,8*X)/8,X)
            assert int(R.eval(Q(1,27))*3**(f-1))==2**(f-1)*y
            z=0
            for k in range(prec):
                if int(R.eval(z))%(2<<k): z+=1<<k
            assert int(R.eval(z))%(1<<prec)==0
            assert v2(27*z-1)==V
            for last,bits in points:
                j=next((j for j in range(1,len(a)) if bits[j]!=a[j]),None)
                if j is not None:
                    assert v2(z-last)==V+s[j]+2+v2(a[j]-bits[j])
            points.append((z,a))
            factors=L.factor_list()[1]
            [(A,m)]=[(A,m) for A,m in factors if v2(A.eval(Q(8,27))*27**A.degree())>v2(A.nth(0))]
            w=abs(int(A.eval(Q(8,27))*27**A.degree()))
            assert m==1 and v2(w)==V+v2(A.nth(0))
            # 3*N+1-F can be positive for a nonfailure test prefix.
            assert y*3**max(0,3*L.degree()+1-f)%(w>>v2(w))==0

if __name__=='__main__':
    constants()
    test()
    print('Degree constants, sample factors and lifted root distances passed.')
