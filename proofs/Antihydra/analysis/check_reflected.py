"""Enumerate first hits by integer iteration, then test every possible target."""
from math import comb
from collections import Counter
def word(x,n):
    w=0
    first=None
    for i in range(n):
        w|=(x%2)<<i
        if first is None and w.bit_count()*3<i+1:first=i+1
        x=(3*x+x%2)//2
    return w,first,x

def bridge(K):
    C={0:1}
    for j in range(1,2*K+1):
        C={i:C.get(i-1,0)+C.get(i,0) for i in range(j+1)
           if 5+3*min(i,j-i)>=j}
    return C[K]

def test(n):
    q=2**n
    k=(n-1)//3
    K=k-3
    F={a:w for a in range(1,q,16) for w,t,_ in [word(7*a,n)] if t==n}
    b=bridge(K)
    assert 4*b>=3*comb(2*K,K)
    counts=Counter()
    for a in range(1,q,16):
        w,t,_=word(7*a,n)
        # General prefix with same low four bits but arbitrary target multiplier a.
        m=4
        while m<=4+2*K and m-4-(w%(1<<m)>>4).bit_count()<K:m+=1
        if m>4+2*K or (t is not None and t<=m):
            assert t!=n
            continue
        x4=word(7*a,4)[2]
        xm=word(7*a,m)[2]
        p=2*7*a-(2*x4+1)*pow(2*pow(3,-1,q),4,q)+(xm+1)*pow(2*pow(3,-1,q),m,q)
        S=p*pow(7,-1,q)%q
        mid=(1<<m)-16
        pairs=[u for u,U in F.items() if (v:=(S-u)%q) in F and
               ((U^F[v])&mid)==mid and not ((U&F[v])>>m)]
        counts[len(pairs)]+=1
        assert len(pairs)<=b and (len(pairs)==b)==(t==n)
        if t==n:
            assert len(pairs)==b
            assert all(u!=(S-u)%q for u in pairs)
            # Pick the larger nonwrapping sum class after deleting a and its partner.
            groups=Counter(u+(S-u)%q for u in pairs if a not in (u,(S-u)%q))
            if groups:
                total,size=groups.most_common(1)[0]
                small=[u for u in pairs if u*2<total and u+(S-u)%q==total and a not in (u,(S-u)%q)]
                assert len(small)*4>=b-2 and 2*len(small)==size
                assert len(small)<2 or min(v-u for u,v in zip(small,small[1:]))*(len(small)-1)<q
        elif t is None: assert not pairs
    print('N',n,'first hits',len(F),'bridge count',b,'pair histogram',dict(counts))
if __name__=='__main__':
    for n in (13,16,19):test(n)

def prime_example():
    # Small positive control with a different target. No asymptotic GRH bound used.
    from math import isqrt
    n=16
    q=1<<n
    for a in range(1,q,16):
        w,t,_=word(7*a,n)
        if t==n:break
    else:raise AssertionError
    m=4
    while m-4-(w%(1<<m)>>4).bit_count()<2:m+=1
    z=2*7*a-(2*word(7*a,4)[2]+1)*16*pow(81,-1,q)+ (word(7*a,m)[2]+1)*pow(2*pow(3,-1,q),m,q)
    S=z*pow(7,-1,q)%q
    F={u:U for u in range(1,q,16) for U,j,_ in [word(7*u,n)] if j==n}
    A={u for u,U in F.items() if (S-u)%q in F and ((U^F[(S-u)%q])&((1<<m)-16))==(1<<m)-16 and not ((U&F[(S-u)%q])>>m)}
    primes={p for u in A for p in range(q+u,64*q,q) if all(p%i for i in range(3,isqrt(p)+1,2))}
    H,pairs=max(((h,sorted(p for p in primes if p<h-p and h-p in primes)) for h in range(S,128*q,q)),key=lambda item:len(item[1]))
    assert len(pairs)>=2
    p,r=min(zip(pairs,pairs[1:]),key=lambda pair:pair[1]-pair[0])
    assert all(word(7*x,n)[1]==n for x in (p,r,H-r,H-p))
    print('positive control, target multiplier, m, H, number of pairs, primes:',a,m,H,len(pairs),(p,r,H-r,H-p))
if __name__=='__main__':prime_example()
