from itertools import product
from math import prod
P=1000003
def monomials(d,j,q):
    yield ()
    for i in range(j,min(d,q)+1):
        for tail in monomials(d-i,i,q):
            yield (i,)+tail

def check(w,starts,K):
    q=len(starts)+1
    D=min(2*K[0]-1,*[(i+2)*k-1 for i,k in enumerate(K) if i])
    M=list(monomials(D,2,q))
    B=512
    J=len(w)-1
    A=[2**i*3**(J-i) for i in range(J+1)]
    C=[7*3**(J+1)]+[sum(A[j]*int(w[j]) for j in range(s,t)) for s,t in zip(starts,starts[1:]+[J+1])]
    basis={}
    for f in product(*(range(69,69+6*k,6) for k in K)):
        shifts=[0]+[v*A[i] for i,v in zip(starts,f)]+[0]
        x=[B*c+u-v for c,u,v in zip(C,shifts,shifts[1:])]
        assert sum(x)==B*sum(C) and min(x)>0 and len(set(x))==q
        assert x[-1]%3 and [v&-v for v in x[1:]]==[2**s for s in starts]
        p=[sum(pow(y,i,P) for y in x)%P for i in range(q+1)]
        row=[prod(p[j] for j in m)%P for m in M]
        for i,a in enumerate(row):
            if not a:continue
            if i not in basis:
                basis[i]=[t*pow(a,-1,P)%P for t in row]
                break
            row=[(t-a*b)%P for t,b in zip(row,basis[i])]
    print(q,D,len(basis),len(M),prod(K))
    assert len(basis)==len(M)
check('11101',[0,2],[6,4])
check('11101001',[0,2,4],[6,4,3])
check('11101001001',[0,2,4,7],[6,4,3,3])
check('11101001001',[0,1,2,4,7],[6,4,3,3,2])
# conservative endpoint bounds, l >=4096
assert 36*4096*10000<2**40
assert .9183/.94<.977 and .978+1.01*.0042+.006<.99
assert 2**16>2000
# Explicit scale and alphabet check for the unrestricted obstruction.
for q in (10**6,10**6+1,2**1024):
    m=(q+1)//2
    K=(q+4)//5
    assert 10*(m+1)*K>q*q
    assert 100*(m+2*K)<91*q
    assert 101*91*q<10000*(q-1)
print("unrestricted obstruction margins passed")
