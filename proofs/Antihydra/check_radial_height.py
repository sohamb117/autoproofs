"""Exact inequalities and small orbit checks for the height polynomial."""
from fractions import Fraction as Q
from math import comb
def data(n):
    y=[7]
    for _ in range(n):
        y.append((3*y[-1]+1)//2)
    return y,[a%2 for a in y[:-1]]
def constants():
    n=20
    t=Q(2,3)
    y,u=data(n)
    T=[[1]+[0]*n,[-1,2]+[0]*(n-1)]
    for i in range(2,n+1):
        T.append([(4*T[i-1][j-1] if j else 0)-2*T[i-1][j]-T[i-2][j]
                  for j in range(n+1)])
    p=[Q(14)]+[Q(0)]*n
    for i in range(n):
        if u[i]:
            p=[a+t**(i+1)*b for a,b in zip(p,T[i+1])]
    B=[sum(p[j]*comb(k,j)/comb(40,j) for j in range(1,min(n,k)+1))
       for k in range(1,41)]
    assert min(B)>Q('.032')
    low=p[0]-2*t**20
    high=sum(p)+2*t**20
    slope=sum((i+1)*t**(i+1)*a for i,a in enumerate(u))+46*t**20
    assert low>Q('13.339') and high<Q('15.729') and slope<Q('4.5')
    assert Q('15.729')/Q('13.339') < Q('1.18')
    assert Q('4.5')/Q('13.339')<Q('.34')
    assert 2*Q('1.729')/Q('13.339')<Q('.26')
    assert 7*t*Q(4,3)/256/(1+Q('.34')/156000)**2>Q('.024')
    for a,n in ((1,21),(7,19)):
        for d in range(1,n):
            gap=(-a*3**d)%(2**d)
            assert 50*156000*gap>=9*d*a*3**d
    print('radial constants verified')
def valuation(t,p):
    assert t
    n=0
    while t%p==0:
        n+=1
        t//=p
    return n
def samples():
    import sympy as s
    X=s.Symbol("X")
    for F in (14,17,19,24,29,36,38,39,40,45,46,54,56,62,69,79):
        y,u=data(F)
        S=[i for i in range(F) if u[i]]
        L=F-1-S[-1]
        if not L:continue
        v=valuation(y[F],2)
        D=F-1
        Y=s.Poly(sum(y[i]*X**(D-i) for i in range(F)),X)
        P=s.Poly((2*X-3)*Y.as_expr(),X)
        assert P.as_expr()==14*X**F+sum(X**(D-i) for i in S)-2*y[F]
        assert valuation(y[D],2)==v+1 and valuation(y[D],3)==L-1
        for l in range(2,F+1):
            if l>10 and L%l and F%l:continue
            j=min(i for i in [F]+[D-i for i in S] if i%l)
            C=s.Poly(s.cyclotomic_poly(l,X),X)
            QY=s.Poly(sum(y[i]*3**(D-i)*2**i*X**(D-i)
                          for i in range(F)),X)
            R=abs(int(C.resultant(QY)))
            phi=C.degree()
            ord_z=l//s.gcd(l,j)
            f=valuation(int(s.cyclotomic_poly(ord_z,X).subs(X,1)),3)
            g=valuation(int(C.eval(1)),3)
            assert valuation(R,3)==(j-1)*phi+f*(phi//s.totient(ord_z))-g
        # Full resultant and lower bound for the last two consecutive gaps
        h=S[-1]-S[-2]
        norm=abs(int(Y.resultant(s.Poly((2*X)**L-3**L,X))))
        assert valuation(norm,3)>=(L+h)*(L-1)
        for q in (1,3,4,7):
            for r in (0,2*y[F],2*y[F]+3**(L+h),1):
                T=abs(int(Y.resultant(s.Poly(q*X**L-r,X))))
                if not T:continue
                b=2*q*y[F]-r
                for p,c,w in ((2,L,Q(1+v,L)),(3,L-1,Q(1))):
                    a=(L+h)*w+valuation(q,p)
                    if b:a=min(a,valuation(b,p))
                    assert valuation(T,p)>=a*c
    print("sample valuations verified")
if __name__=="__main__":
    constants()
    samples()

def combination_checks():
    import sympy as s
    from random import Random
    rng=Random(7)
    X=s.Symbol("X")
    for F in (14,19,32,40,46,56,62):
        y,u=data(F)
        D=F-1
        r=[D-i for i in reversed(range(F)) if u[i]]+[F]
        K=len(r)-1
        L=r[0]
        if L==0:continue
        Y=s.Poly(sum(y[i]*X**(D-i) for i in range(F)),X)
        for trial in range(K+6):
            q=([int(j==trial) for j in range(K)] if trial<K
               else [rng.randint(-2,2) for j in range(K)])
            R=s.Poly(2*y[F]*sum(q)-sum(sum(q[j:])*X**r[j] for j in range(K)),X)
            if R.is_zero:continue
            if trial<K:assert R.degree()==r[trial]
            norm=abs(int(Y.resultant(R)))
            if trial<K:assert norm and norm%y[D]**r[trial+1]==0
            if not norm:continue
            for p,mul,w in ((2,L,Q(1+valuation(y[F],2),L)),(3,L-1,Q(1))):
                mp=mul*min(valuation(a,p)+w*r[j+1] for j,a in enumerate(q) if a)
                assert valuation(norm,p)>=mp
            n=R.degree()
            energy=sum(Q(int(R.nth(j)))**2*Q(3,2)**(2*j) for j in range(n+1))
            val=Q(R.eval(s.Rational(3,2)))
            z=Q(52*n,100*F)
            lower_exp=1+z+z*z/2+z**3/6+z**4/24
            B=(F*lower_exp*energy-val**2)/D
            assert norm**2<=7**(2*n)*B**D
    print("combination checks passed")
if __name__=="__main__":combination_checks()
