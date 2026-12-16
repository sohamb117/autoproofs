"""Direct residue convolutions for the prime endpoint test, without GRH."""
from collections import Counter
from math import comb

def data(n):
    for p in range(1,1<<n,2):
        x=p; total=mask=0
        for i in range(n):
            if x%2==0: total+=1;mask|=1<<i
            x+=x//2
        yield p,(total,mask,x%3**n)

def count(n,seed,A,verify=True):
    k=(n-1)//3; Q=1<<n; M=2**(2*k+1)
    counts=Counter()
    double={}
    for p,(r,u,x) in A.items():
        q=(2-seed-p)%Q
        s,v,y=A[q]
        if r+s!=2*k+1:continue
        z=(x+y)%3**n
        counts[z]+=1
        if verify:
            assert double.setdefault(z,(u&v,u|v))==(u&v,u|v)
    a=seed;e=0
    for i in range(n):
        e+=1-(a&1)
        a+=a//2
    peak=max(counts.values(),default=0)
    if verify:
        assert (peak==M)==(e==k)
        assert e==k or 4*peak<=M
        by_j=Counter()
        for z,m in counts.items():
            j=double[z][0].bit_count()
            assert m*4**j==M
            by_j[j]+=1
        assert all(c<=comb(n,j) for j,c in by_j.items())
        t=1
        while 4**t<16*n:t+=1
        assert (sum(v**t for v in counts.values())*2>M**t)==(e==k)
    return e,peak,M,len(counts),sum(counts.values()),sum(v==M//4 for v in counts.values())

if __name__=='__main__':
    for n in (4,7,10,13,16,19):
        A=dict(data(n))
        targets=range(2,(1<<n)+1,2) if n<=10 else (8,22,42,98,2*(2**n//7))
        for a in targets: count(n,a,A)
        print(n,'checks:',len(targets),'seed 8:',count(n,8,A),'seed 22:',count(n,22,A))

def tilted(n,seed,A):
    """Allow every pair with combined even count above the cutoff."""
    Q=1<<n
    cells=Counter()
    pattern={}
    for p,(r,u,x) in A.items():
        q=(2-seed-p)%Q
        s,v,y=A[q]
        if r+s<n-(n-1)//3:continue
        z=(x+y)%3**n
        assert pattern.setdefault(z,(u&v,u|v))==(u&v,u|v)
        cells[z]+=1<<(2*n-r-s)
    for z,v in cells.items():
        assert v==1<<(2*n-2*pattern[z][0].bit_count())
    t=1
    while 4**t<16*n:t+=1
    e=0;x=seed
    for _ in range(n):
        e+=1-x%2;x+=x//2
    total=sum(v**t for v in cells.values())
    assert (total*2>1<<(2*n*t))==(3*e<n)
    return max(cells.values(),default=0)/2**(2*n),sum(cells.values())/2**(2*n)

if __name__=='__main__':
    for n in (4,7,10,13,16,19):
        A=dict(data(n))
        targets=range(2,(1<<n)+1,2) if n<=10 else (8,22,42,98,2*(2**n//7))
        for a in targets: tilted(n,a,A)
        print('tilted',n,'seed 8 peak and total',tilted(n,8,A),'seed 22',tilted(n,22,A))
