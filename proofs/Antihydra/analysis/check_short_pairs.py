"""Check the short-gap amplifier in exact integers."""
from collections import Counter
from functools import lru_cache

def bits(x,n):
    r=0
    for i in range(n):
        r|=(x%2)<<i
        x=(3*x+x%2)//2
    return r

@lru_cache(None)
def coupled(x,y,n):
    # Total probability times 2**n
    if not n: return 1
    if x%2 and not y%2: return 0
    if x%2:
        return sum(coupled((3*x+s)//2,(3*y+s)//2,n-1) for s in (-1,1))
    return 2*coupled(3*x//2,(3*y+y%2)//2,n-1)

def test(a,n,d):
    Q,D=2**n,2**d
    w=bits(a,n)
    A=[u for u in range(Q) if bits(u,n)&w==0]
    assert len(A)==Q>>w.bit_count()
    C=Counter((v-u)%Q for u in A for v in A)
    P=[C[x]*Q//len(A) for x in range(Q)]
    assert all(coupled(j,j+a,n)==P[j] for j in range(Q))
    scores=[2*sum((D-j)*P[b*j%Q] for j in range(1,D)) for b in range(1,Q,2)]
    # Denominator D*Q. Exact odd-step mean, including the final truncated sum.
    R=D*len(A)
    assert min(scores)>=D*(R-Q)
    assert sum(scores)==D*D//2*(Q*len(A)-sum(P[j] for j in range(0,Q,D)))
    assert sum(scores)==D*(Q//2)*(R-(Q>>((w>>d).bit_count())))
    k=(n-1)//3
    assert (min(scores)>=D*(D*(Q>>k)-Q))==(w.bit_count()<=k)
    if w.bit_count()>k:
        assert sum(x>=D*(D*(Q>>k)-Q) for x in scores)*(D>>k)<=Q
    if d>=k+2:
        assert (min(scores)*4>=3*D*D*(Q>>k))==(w.bit_count()<=k)
    return min(scores)/(D*Q),scores[0]/(D*Q),max(scores)/(D*Q)

if __name__=='__main__':
    count=0
    for n in (4,7,10,13):
        k=(n-1)//3
        for a in ([7,21,1,5,11,15] if n<13 else [7,21,11]):
            for d in sorted({k+1,k+2,min(k+4,n),min(k+3,n)}):
                values=test(a,n,d)
                count+=1
                if d==k+2: print('N, gap, odd count, min/step1/max:',n,a,bits(a,n).bit_count(),values)
            coupled.cache_clear()
    print(count,'exact checks passed')
    n,a,d=16,40173,7
    assert a==7*5739
    assert all(3*bits(a,i).bit_count()>=i for i in range(1,n+1))
    D=2**d
    score=2*sum((D-j)*coupled(j,j+a,n) for j in range(1,D))
    assert score*512==2165*D*2**n
    print('Surviving multiplier 5739, unit spacing:',score/(D*2**n))
