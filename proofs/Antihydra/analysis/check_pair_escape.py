"""Finite arithmetic checks for pair_escape.md, no test of asymptotic constants."""
from fractions import Fraction as F
from math import gcd
def orbit(d,n):
    x=[d]
    for _ in range(n):
        x.append((3*x[-1]+x[-1]%2)//2)
    return x

def block(bits):
    c=0
    for j,w in enumerate(bits):
        c=3*c+(w<<j)
    return c

cnt=0
for seed in [7,21,35,77]:
    x=orbit(seed,160)
    bits=[u%2 for u in x]
    z=[F(2,3)**i*d for i,d in enumerate(x)]
    for N in range(2,len(x)):
        ones=[i for i in range(N) if bits[i]]
        J=ones[-1]
        v,r=divmod(x[N],3**(N-J-1))
        assert r==0
        for s in ones[1:]:
            A=block(bits[:s])
            B=block(bits[s:J+1])
            D=3**(J+1)
            t=[seed*D,3**(J+1-s)*A,(1<<s)*B]
            assert sum(t)==(1<<N)*v
            assert gcd(*t)<=seed and B%3
            assert [F(val,D) for val in t]==[seed,z[s]-seed,z[N]-z[s]]
            assert A*B<D
            cnt+=1
print("verified split tuples",cnt)
# Distinct one indices give distinct normalized values. Check full rank of
# monomial evaluation on modest disjoint sequences of pairs, modulo a prime.
p=1000003
x=orbit(7,800)
u=[d*pow(2*pow(3,-1,p),i,p)%p for i,d in enumerate(x) if d%2]
def rank(rows):
    basis={}
    for v in rows:
        for j,c in enumerate(v):
            if not c: continue
            if j not in basis:
                basis[j]=[z*pow(c,-1,p)%p for z in v]
                break
            v[:]=[(z-c*y)%p for y,z in zip(basis[j],v)]
    return len(basis)
for offset in [1,2,3,7,17]:
    # Adjacent odd positions with a given gap can sit on low-degree curves
    # in a finite sample, especially for runs of ones.
    D=6
    rows=[[pow(a,i,p)*pow(b,j,p)%p for i in range(D+1) for j in range(D-i+1)]
          for a,b in zip(u,u[offset:])]
    k=rank(rows)
    print("offset, degree, rank",offset,D,k)
    assert k==len(rows[0])
# Two additional cuts, one prescribed cut, and the endpoint. Check the
# polynomial interpolation argument after specializing the two fixed values.
from itertools import product
for D in range(1,6):
    pts=[(u[i],u[40],u[j],u[80]) for i,j in product(range(2,3+D),range(51,52+D))]
    rows=[]
    for a,b,c,d in pts:
        groups=[(a-7)%p,(b-a)%p,(c-b)%p,(d-c)%p]
        assert (7+sum(groups)-d)%p==0
        rows.append([pow(groups[0],h,p)*pow(groups[2],k,p)%p
                     for h in range(D+1) for k in range(D+1-h)])
    assert rank(rows)==(D+1)*(D+2)//2
print("specialized grids passed through degree 5")
