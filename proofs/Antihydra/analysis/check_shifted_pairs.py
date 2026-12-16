"""Exact tests of the shift-seven amplification and the spectral constants."""
from collections import Counter

def T(x):
    return (3*x+(x&1))//2

def paths(n,shift=7,odd=True):
    law={shift:0}
    for i in range(n):
        fresh={}
        for d,k in law.items():
            children={T(d)} if i==0 and odd else {3*d//2,T(d)}
            for y in children:
                assert y not in fresh
                fresh[y]=k+(d&1)
        law=fresh
    return law

def test(n,shift):
    hist=Counter()
    free=Counter()
    x=shift
    E=0
    for _ in range(n):
        E+=x&1
        x=T(x)
    for v in range(1,1<<n,2):
        u=v+((shift>>n)+1)*(1<<n)
        y=u-shift
        ok=True
        count=0
        for _ in range(n):
            ok &= (u&1)>=(y&1)
            count+=y&1
            u,y=T(u),T(y)
        hist[u-y]+=1
        assert ok==(u-y==x)
        if ok:free[count]+=1
    from math import comb
    assert free==Counter({i:comb(n-E,i) for i in range(n-E+1)})
    assert hist==Counter({y:1<<(n-k) for y,k in paths(n,shift).items()})
    assert hist[x]==1<<(n-E)
    if 3*E==n-1:
        assert 2*sum(free[i] for i in range(E+1))==hist[x]
for n in range(1,17):
    for shift in [7,21,35,77]:
        test(n,shift)
for odd,n,y,x,k,j in [(False,16,4374,5165,5,10),(True,28,638361,670206,9,16)]:
    law=paths(n,7,odd)
    assert law[y]==min(law.values())==k
    assert max(law)==x and law[x]==j
    for i in range(1,n,3):
        assert 3*min(paths(i,7,odd).values())>=i
    print('odd only',odd,'first mode obstruction',n,'number of endpoints',len(law))
# Generous bounds at N=10^6 using ln N<14 and log2 N<20.
N=10**6
assert 12*(N+2)+1+8*3*(24*20)*(24*14)<100*N
assert 1000**2<=N
print('64 complete histograms and numerical constants passed')

for odd in (True,False):
    for shift in (7,21,35,77):
        for n in range(1,29):
            law=paths(n,shift,odd)
            end=max(law)
            tail=0
            for y in sorted(law,reverse=True):
                mass=1<<(n-law[y])
                assert y==end or mass<=tail
                tail+=mass
            assert tail==1<<(n-int(odd))
print('224 upper-tail checks passed')
