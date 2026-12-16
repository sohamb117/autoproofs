"""Exact checks for the two shifted LCM growth products."""
from math import comb, lcm
from fractions import Fraction as F
# An integer has log2 strictly below its bit length, and at least that length minus one.
# Keeping only these two bounds avoids multiplying multi-million-bit products.
def compare(terms):
    lo=sum(t*x[0]-x[1]*max(t,0) for t,x in terms)
    hi=sum(t*x[0]-x[1]*min(t,0) for t,x in terms)
    assert lo>0 or hi<0
    return lo>0

def kernels(N,seed,U):
    L=[1]*(N+1)
    R=[1]*(N+1)
    l=[0]*(N+1);r=l.copy()
    for u in range(1,U+1):
        x=seed+(u<<N)
        a=b=1
        for j in range(N+1):
            a=lcm(a,x)
            b=lcm(b,x+1)
            L[j]*=a
            R[j]*=b
            x=(3*x+1)//2
        if u%64==0 or u==U:
            for j in range(N+1):
                l[j]+=L[j].bit_length()
                r[j]+=R[j].bit_length()
                L[j]=R[j]=1
    return [[(y,(U+63)//64) for y in z] for z in [l,r]]

def check(N,seed):
    U=N**3
    L,R=kernels(N,seed,U)
    X,Y=kernels(N,seed+(U<<N),U)
    c=(comb(2*U,U).bit_length(),1)
    d=seed
    e=0
    bad=[]
    for n in range(1,N+1):
        e+=d%2
        d=(3*d+1)//2
        for h,f,m in [(X[n],L[n],e+1),(Y[n],R[n],n-e+1)]:
            # 1/6 precision for count of distinct moving values
            assert compare([(6,h),(-6,f),(1-6*m,c)])
            assert compare([(-6,h),(6,f),(1+6*m,c)])
        ok=compare([(4,X[n]),(2,R[n]),(-1,c),(-2,Y[n]),(-4,L[n])])
        assert ok==(3*e>=n)
        if not ok:bad.append(n)
    print('horizon',N,'seed',seed,'failed balances',bad,'final count',e)
for N in [16,20]:
    for seed in [7,21]:check(N,seed)
