"""Check the identities and radical majorant in resonance.md, without assuming abc."""
from math import gcd, lcm
from fractions import Fraction as F
from random import Random
from functools import cache

@cache
def rad(n):
    assert n>0
    p=2
    r=1
    while p*p<=n:
        if n%p==0:
            r*=p
            while n%p==0:
                n//=p
        p+=1
    return r*n

def rho(n):
    u=rad(n)
    return u//gcd(6,u)

def digits(d,N):
    ds=[d]
    for _ in range(N):
        ds.append((3*ds[-1]+1)//2)
    return ds,[x%2 for x in ds[:-1]]

def code(w):
    return sum(u*2**i*3**(len(w)-i-1) for i,u in enumerate(w))

cuts=0
for seed in range(1,101):
    ds,w=digits(seed,16)
    for j in range(1,17):
        if not w[j-1]: continue
        for t in range(j):
            h=j-t
            D=code(w[t:j])
            A=3**h*ds[t]
            C=2**h*ds[j]
            assert A+D==C and D%3 and D<3**h
            g=gcd(A,D)
            assert ds[t]%g==0 and (C//g)**2>C
            R=rad(A//g)*rad(D//g)*rad(C//g)
            assert R*g<=6*rho(ds[j])*min(rho(ds[t])*D,ds[t]*rho(D))
            defect=max(F(ds[t],rho(ds[t])), F(3**h,rho(D)))
            assert R*defect<=6*rho(ds[j])*(C//g)
            cuts+=1
print('radical and gcd checks',cuts)

rng=Random(7)
a=F(2,3)
ds,w=digits(7,300)
for test in range(3000):
    N=rng.randint(1,300)
    k=rng.randint(0,min(10,(N+1)//2))
    cuts=sorted(rng.sample(range(N+1),2*k))
    coords=[F(7)]
    L=1
    last=0
    for l,r in zip(cuts[::2],cuts[1::2]):
        coords.append(a**last*code(w[last:l])/3**(l-last))
        p=next(p for p in range(1,r-l+1) if w[l+p:r]==w[l:r-p])
        den=3**p-2**p
        L=lcm(L,den)
        cyc=w[l:l+p]
        i=(r-l)%p
        coords.extend([a**l*code(cyc)/den,-a**r*code(cyc[i:]+cyc[:i])/den])
        last=r
    coords.append(a**last*code(w[last:N])/3**(N-last))
    assert len(coords)==3*k+2
    assert sum(coords)==a**N*ds[N]
    assert sum(min(c,0) for c in coords)>-2
    assert all((3**N*L)%c.denominator==0 for c in coords)
print('separated interval decompositions',test+1)
