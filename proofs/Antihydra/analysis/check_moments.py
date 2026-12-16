"""Exact determinant and separation tests on orbit pairs, with a rational grid."""
from itertools import combinations
from math import comb

def determinant(A):
    A=[list(row) for row in A]
    den=1
    for j in range(len(A)-1):
        p=A[j][j]
        assert p!=0
        for i in range(j+1,len(A)):
            for k in range(j+1,len(A)):
                a,r=divmod(p*A[i][k]-A[i][j]*A[j][k],den)
                assert not r
                A[i][k]=a
        den=p
    return A[-1][-1]

def test(n,W,delta):
    x=8
    # upper approximation to log2(3/2), in units 1/1000
    starts=[]
    for i in range(n):
        if not x%2:starts.append(585*i+1000*len(starts))
        x=3*x//2
    pos=[(s-j*1000)//585 for j,s in enumerate(starts)]
    good=[s for j,s in enumerate(starts) if 0<j<len(starts)-2 and
          s-starts[j-1]<W-delta and starts[j+2]-s<W-delta]
    phase=max((s%(2*W) for s in good),key=lambda p:sum((t-p)%(2*W)<delta for t in good))
    cells={}
    for i,s in zip(pos,starts):
        cells.setdefault((s-phase)//W,[]).append(i)
    pairs=[]
    for s in good:
        if (s-phase)%(2*W)>=delta:continue
        k=(s-phase)//W
        left=cells[k-1];right=cells[k]
        assert len(left)>=1 and len(right)>=3
        def val(terms):
            return sum(2**i*3**(n-i) for i in terms)
        a,b,c=val(left),val(right[:1]),val(right[1:])
        assert a!=c and max(a+b,c+b)<(min(pairs[-1][0],pairs[-1][2]) if pairs else 10*3**n)
        pairs.append((a,b,c))
    assert len(pairs)*2*W>=len(good)*delta
    print('length, eligible, pairs',n,len(good),len(pairs))
    return pairs

pairs=test(400,13000,1500)
r=min(6,len(pairs))
assert r>=4
mat=[[a**j+(b+c)**j-(a+b)**j-c**j for j in range(2,r+2)] for a,b,c in pairs[:r]]
for k in range(1,r+1):
    for rows in combinations(mat,k):
        assert determinant([row[:k] for row in rows])
print('nonzero determinants',2**r-1)
test(4000,13000,50)
