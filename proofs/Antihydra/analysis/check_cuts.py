"""Finite checks of the interpolation and grouped orbit identities."""
from itertools import combinations, combinations_with_replacement
from math import gcd, prod

def cuts(pieces,d):
    for indices in combinations(range(1,len(pieces)),d):
        yield tuple(sum(pieces[i:j]) for i,j in zip((0,)+indices,indices+(len(pieces),)))

def rank_test(d):
    # Include repeated copies of a fixed entry. Full rank modulo a prime
    # certifies full rank of the integer matrix over Q.
    p=1000003
    q=d+3
    mon=list(combinations_with_replacement(range(q),d))
    basis={}
    from random import Random
    rng=Random(710)
    data=list(cuts([2**j for j in range(2*d+1)],d))
    for _ in range(25):
        rng.shuffle(data)
        for row in data:
            a=list(row+(7,7))
            rng.shuffle(a)
            v=[prod(a[j] for j in t)%p for t in mon]
            for j in range(len(v)):
                if not v[j]:continue
                if j not in basis:
                    iv=pow(v[j],-1,p)
                    basis[j]=[c*iv%p for c in v]
                    break
                v=[(c-v[j]*b)%p for c,b in zip(v,basis[j])]
            if len(basis)==len(mon):return len(basis)
    raise AssertionError((d,len(basis),len(mon)))

def orbit(n,d,L):
    pos=[]
    x=8
    for i in range(n):
        if x%2==0:pos.append(i)
        x=3*x//2
    J=pos[-1]
    a=[2**i*3**(J-i) for i in pos]
    seed=7*3**(J+1)
    H,v=divmod((x-1)*2**n,3**(n-1-J))
    assert v==0 and H==sum(a)+seed
    fixed=[seed]
    start=2*d+1
    while start<len(pos):
        end=start
        while end+1<len(pos) and 3**(pos[end+1]-pos[start]+1)*2**(end-start+2)<2**(L+pos[end+1]-pos[start]+1):
            end+=1
        t=pos[end]; s=pos[start]
        c=sum(a[start:end+1])
        r,rem=divmod(c,2**s*3**(J-t))
        assert not rem and 0<r<3**(t-s+1) and gcd(r,6)==1
        fixed.append(c)
        start=end+1
    count=0
    for row in cuts(a[:2*d+1],d):
        assert sum(row)+sum(fixed)==H
        assert gcd(*row,*fixed) in (1,7)
        count+=1
    return count

if __name__=='__main__':
    print('ranks',[rank_test(d) for d in range(1,5)])
    print('grouped identities',sum(orbit(n,d,9) for n in (80,150,300,1000,3000) for d in range(1,7)))
