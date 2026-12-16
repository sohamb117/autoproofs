"""Exact spot checks for effective_rows.md. Run with SymPy."""
from sympy import Matrix, symbols, cancel, diff

from fractions import Fraction

x,t,y=symbols("x t y")
def change(f):
    return [sum((i+1)*y**i*v for i,v in enumerate(f)),*f[1:]]
def wr(f,b):
    rows=[Matrix([f])]
    for i in range(1,len(f)):
        rows.append(rows[-1].diff(x)*b)
    return Matrix.vstack(*rows).det(method='berkowitz')
f=[1,x,x**2+y*x,x**4]
b=x*(1-x)
assert cancel(wr(change(f),b)-b**6*wr(f,1))==0
assert wr(f,1)!=0
def hh(f,M):
    def d(row,i):
        return M[i,0]*row.diff(x)+M[i,1]*row.diff(t)
    row=Matrix([f])
    return Matrix(2,2,lambda i,j:Matrix.vstack(row,d(row,0),d(row,1),d(d(row,j),i)).det(method='berkowitz')).det()
M=Matrix([[x,1],[0,t]])
f=[1,x,t,x**2+t**2]
g=change(f)
g[0]+=y**2
assert cancel(hh(g,M)-(1+y**2)**2*M.det()**4*hh(f,Matrix.eye(2)))==0
assert hh(f,Matrix.eye(2))==4
assert hh([1,x,t,x**2],M)==0

# Rank after quotient by constants is affine dimension of the set of columns.
def rank(cols):
    u,*tail=sorted(cols)
    return Matrix([[a-b for a,b in zip(v,u)] for v in tail]).rank() if tail else 0
def bits(d,n):
    w=[]
    for _ in range(n):
        w.append(d%2)
        d=(3*d+d%2)//2
    return w,d
def test(d,N):
    w,_=bits(d,4*N)
    exceptional=[]
    for m in range(1,N+1):
        rows=[w[i*m:(i+1)*m] for i in range(4)]
        r=rank(set(zip(*rows)))
        if r<=2:exceptional.append((m,r))
        if m<=16:
            a=Fraction(2,3)
            assert d+sum(a**(j*m+i)*v/3 for j,row in enumerate(rows) for i,v in enumerate(row))==a**(4*m)*bits(d,4*m)[1]
    return exceptional
for d in (7,21):
    print(d,test(d,1024))
for m in range(1,101):
    d=7*(-pow(21,-1,2**(4*m))%2**(4*m))
    assert bits(d,4*m)[0]==[1]+[0]*(4*m-1)
print('identities and adversarial family passed')
