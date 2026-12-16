"""Small checks for partition_conics.md, using standard Python."""
from itertools import product,combinations
from fractions import Fraction as Q
from check_sparse_masks import check as old_check

def signatures(k):
    seen=set()
    for p in product(range(4),repeat=k):
        if len(set(p))<4 or p.index(0)>p.index(2):continue
        def test(i,j):
            a,b,c=[int(p[i]==r)-int(p[j]==r) for r in range(3)]
            return b*b-4*a*c
        sig=tuple(test(i,j) for i,j in combinations(range(k),2))
        assert set(sig)=={0,1,4} and sig not in seen
        seen.add(sig)
    assert 2*len(seen)==4**k-4*3**k+6*2**k-4
    return len(seen)

def check_orbit(n):
    w=[]
    x=7
    for _ in range(n):
        w.append(x&1)
        x=(3*x+w[-1])//2
    J=n-1-w[::-1].index(1)
    H=2**n*(x//3**(n-1-J))
    a=[0,4,8,12,16,J+1]
    assert J>=19
    def v2(y):return (y&-y).bit_length()-1
    M=[2**i*3**(J-i) for i in range(J+1)]
    def test(mask):
        G=[sum(M[i]*(1+w[i]) for i in range(l,r)) for l,r in zip(a,a[1:])]
        G[0]+=6*3**(J+1)
        G[-1]+=2**(J+1)
        for j in range(1,5):
            i=a[j]
            val=w[i]*M[i]+mask[j-1]*M[i+1]
            G[j]-=val
            G[j-1]+=val
            assert v2(G[j])==i
        assert min(G)>0 and sum(G)==H
        G.append(-H)
        for r in range(1,len(G)):
            for S in combinations(G,r):
                assert sum(S) and (abs(sum(S))==H or v2(sum(S))%4==0)
        for p in product(range(4),repeat=len(G)):
            if len(set(p))!=4:continue
            A,B,C=[sum(y for y,i in zip(G,p) if i==j) for j in range(3)]
            assert B*B!=4*A*C
    for mask in product((0,1),repeat=4):test(mask)

if __name__=='__main__':
    print('distinct quadrics', [signatures(k) for k in range(4,9)])
    for n in [25,31,45,58]:check_orbit(n)
    print('64 orbit lists checked')
    L=2**19
    assert 8+3*21<Q('.0002')*L
    assert Q("1.6")*Q(".5849")>Q(".925")+Q(7,L)
    assert 8+Q('2.08')+Q(2,L)<11
    old_check()
