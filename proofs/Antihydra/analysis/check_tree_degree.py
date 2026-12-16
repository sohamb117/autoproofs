"""Integer certificates for the sampling estimate and small interpolation grids."""
from itertools import permutations, combinations
from fractions import Fraction
from math import comb,prod

def certificate(m,M):
    sieve=bytearray([1])*(m*m+1)
    for p in range(2,m+1):
        if sieve[p]:
            for i in range(p*p,len(sieve),p):
                sieve[i]=0
    # One millionth of a bit. Inclusion-exclusion through the fifth term.
    unit=10**6
    cost=unit+(m*(m-1)*unit+2*M-1)//(2*M)
    total=0
    for p in range(5,len(sieve)):
        if not sieve[p]: continue
        h=unit*(m-p-1)
        if p>=m:
            h=(unit*sum((-1)**j*comb(m,j)*p**(5-j) for j in range(2,6)))//p**4-unit-cost
        if h>0:
            j=p.bit_length()-1
            # log2(1+x)>=x on [0,1].
            total+=h*(j*unit+(unit*(p-2**j))//2**j)
    return total//(unit*unit)

def degree_check():
    from sympy import Matrix
    nodes=[Fraction(i*i+3,3**i) for i in range(1,7)]
    m=3
    D=len(nodes)-m
    # Find all monomials in three variables of total degree at most D.
    powers=[(i,j,k) for i in range(D+1) for j in range(D-i+1) for k in range(D-i-j+1)]
    def row(xs):
        return [prod(x**e for x,e in zip(xs,es)) for es in powers]
    assert Matrix([row(xs) for xs in combinations(nodes,m)]).rank()==len(powers)
    # Divided difference of the node polynomial applied to distinct nodes.
    def divided(xs):
        return sum(prod(x-z for z in nodes)/prod(x-y for y in xs if y!=x) for x in xs)
    assert all(divided(xs)==0 for xs in permutations(nodes,m))
    assert divided([nodes[0],nodes[1],Fraction(13)])!=0

if __name__=='__main__':
    N=10**6
    M=2*((N-1)//3)+1
    m=460
    print('lower bound in bits',certificate(m,M),'required',61*N//100)
    assert certificate(m,M)>61*N//100
    assert certificate(m,500499)>=639623
    degree_check()
    print('interpolation checks passed')
