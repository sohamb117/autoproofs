"""Small exact finite-field tests of the high-order nonsquare root statistic."""
from math import isqrt

def dig(n):
    d=7; bits=[]
    for i in range(n):
        bits.append(d%2)
        d=(3*d+bits[-1])//2
    return bits

def check_identity(n):
    w=dig(n)
    x=7
    m=1<<n
    z=2*pow(3,-1,m)%m
    term=1
    f=(pow(z,n+1,m)+(n+24)*pow(z,n,m)+21)%m
    for i,t in enumerate(w):
        f=(f+t*term)%m
        x=(3*x+t)//2
        assert f==(3*x*term*z)%m
        assert f%(1<<(i+1))==0
        if i+1<n:assert (f>>(i+1))%2==w[i+1]
        term=term*z%m

def small(n,lo,hi):
    w=dig(n)
    ps=[p for p in range(lo,hi) if all(p%i for i in range(2,isqrt(p)+1))]
    union=total=collide=0
    for p in ps:
        # Independent filters from explicit orders and from the square map
        squares={j*j%p for j in range(1,p)}
        short={j for j in range(1,p) if any(pow(j,k,p)==1 for k in range(1,n+1))}
        hits=set(); count=0; qroots=0; allroots=0
        for r in range(1,p):
            if r in short:continue
            v=(pow(r,n+1,p)+(n+24)*pow(r,n,p)+21)%p
            a=1
            for b in w:
                if b:
                    v=(v+a)%p
                    if v==0:
                        allroots+=1
                        if r in squares:qroots+=2
                        else:count+=1
                if v==0 and r not in squares:hits.add(r)
                a=a*r%p
        assert count==allroots-qroots//2
        assert count>=len(hits)
        union+=len(hits);total+=count
        collide+=count-len(hits)
    return n,sum(w),len(ps),union,total,collide

for n in (4,10,37,100,301,1000,3001):check_identity(n)
for n in (4,10,16,22,31):print(small(n,200,1000))

def odd_check(n):
    x=8
    m=1<<(n+100)
    z=2*pow(3,-1,m)%m
    b=2042
    term=1
    seen=set()
    for j in range(n):
        if j>=12:
            term=term*z%m
            b=(b-(x%2)*term)%m
            if x%2:
                assert b not in seen
                seen.add(b)
        x=3*x//2
        if j>=12:
            assert b==3*x*term*z%m
            assert (b&-b)==(1<<(j-10))*(x&-x)
    print('distinguished prefixes',n,len(seen))

odd_check(3001)
