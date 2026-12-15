"""Small exact tests of the monic lift and resultant construction."""
from fractions import Fraction as Q
import sympy as sp
X=sp.Symbol('X')
def primitive(r):
    size=2**r-1
    for mask in range(1,2**r,2):
        g=sp.Poly(X**r+sum(X**i for i in range(r) if mask>>i&1),X,modulus=2)
        if not g.is_irreducible:continue
        def power(m):
            a=sp.Poly(X,X,modulus=2)
            b=sp.Poly(1,X,modulus=2)
            while m:
                if m&1:b=(a*b)%g
                m//=2
                a=(a*a)%g
            return b
        if all(not power(size//p).is_one for p in sp.factorint(size)):
            return [int(g.nth(i))%2 for i in range(r+1)]
    raise ArithmeticError
def sample(f):
    u=[0]
    y=7
    for _ in range(f):
        u.append(y%2)
        y=(3*y+1)//2
    while not u[-1]:u.pop()
    N=len(u)-1
    v=(y&-y).bit_length()-1
    h=f+1+v
    C=y//(2**v*3**(f-N))
    assert (2**(N-1)-1)**2>(h-1)**2*2**(N-1)
    W=14+sum(a*X**j for j,a in enumerate(u))
    H=primitive(N-1)
    R=6+sum((H[j]^u[j+1])*X**j for j in range(1,N-1))
    L=sp.Poly(W+(3*X-2)*R,X)
    t=Q(2,3)
    for b in sorted({1,C,*sp.factorint(C)}):
        p0=int(L.diff().eval(t)*3**N)*pow(3,-N,2**N)%(2**N)
        m=C*3**(h+1-N)
        q=b if (p0*b-m)%4==0 else -b
        p=p0
        P=L
        for j in range(1,N-1):
            if (p*q-m)%2**(j+2):
                P+=sp.Poly(2*(3*X-2)*X**j,X)
                p+=6*2**j*pow(3,-j,2**N)
            assert (p*q-m)%2**(j+2)==0
        assert P.is_irreducible and max(abs(int(a)) for a in P.all_coeffs())<=19
        assert P.eval(t)*3**N==2**h*C
        assert P.degree()==N
        # Verify the integral norm independently using a multiplication matrix.
        A=sp.zeros(N,N)
        for i in range(N-1):A[i+1,i]=1
        for i in range(N):A[i,N-1]=-P.nth(i)
        I=sp.eye(N)
        E=(2*I-3*A)*(A.inv()**h)
        assert all(a.is_Integer for a in E)
        assert E.det()==(-1)**(N*h)*C
        assert E.charpoly().as_poly().is_irreducible
        assert all(a.is_Integer for a in ((E-q*I)*A.inv()**N))
        res=abs(P.resultant(sp.Poly(2-3*X-q*X**h,X)))
        assert res==2**h*abs((E-q*I).det())
        assert res and res%(2**(h+N)*b)==0
    print(f,N,h,C)
if __name__=='__main__':
    for f in [14,15,18,21]:sample(f)
