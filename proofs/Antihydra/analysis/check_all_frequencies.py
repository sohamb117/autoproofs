"""Finite algebra and first-hit checks. The asymptotic estimate is not tested."""
from cmath import exp
from math import tau,comb
from random import Random
from collections import defaultdict, Counter
from itertools import combinations
from fractions import Fraction

rng=Random(7)
def val(z,u,q):
    return exp(1j*tau*((z*u)%q)/q)

def branch(N,l,j):
    # Return the unique b with the j prescribed ones.
    good=[]
    for b in range(1<<j):
        x=7*(1+16*(b<<(l*j)))
        bits=[]
        for i in range(4+(l+1)*j):
            bits.append(x%2)
            x=(3*x+1)//2
        if all(bits[-j:]): good.append((b,bits))
    assert len(good)==1
    return good[0]

def check_distribution(N,l,j):
    b,prefix=branch(N,l,j)
    rem=N-len(prefix)-j
    measure=defaultdict(Fraction)
    sizes=[]
    for r in range(1<<j):
        fair=[(r>>i)&1 for i in range(j)]
        h=1+3*sum(prefix+fair)-len(prefix)-j
        k=(rem-h)//3
        assert rem==3*k+h and k>=0 and h>0
        count=h*comb(rem,k)//rem
        sizes.append(count)
        for ones in combinations(range(rem),k):
            w=prefix+fair+[int(i in ones) for i in range(rem)]
            H=1
            for a in w:
                if H<=0:break
                H+=3*a-1
            else:
                assert H==0
                d=-sum(2**i*pow(3,-i-1,2**N)*a for i,a in enumerate(w))%2**N
                m=d*pow(7,-1,2**N)%2**N
                assert m%16==1
                z=(m-1)//16
                assert z%(1<<((l+1)*j))==b<<(l*j)
                y=z>>((l+1)*j)
                assert y not in measure
                measure[y]=Fraction(1,count<<j)
                x=7*m
                for a in w:
                    assert x%2==a
                    x=(3*x+1)//2
    assert sum(measure.values())==1
    for r in range(1<<j):
        assert sum(w for y,w in measure.items() if y%(1<<j)==r)==Fraction(1,1<<j)
    print('distribution',N,l,j,len(measure),sizes)

def reconstruct(n,j,B,S):
    q=1<<n
    freq=rng.sample(range(q),S)
    coeff={u:complex(rng.randint(-5,5),rng.randint(-5,5)) for u in freq}
    M=max(Counter(u%(1<<B) for u in freq).values())
    D=M.bit_length()
    assert n-j*D>=B
    wt={u%(q>>(D*j)):1 for u in freq}
    result=0j
    for l in reversed(range(D)):
        b,_=branch(n+4,l,j)
        mod=q>>(l*j)
        nextmod=mod>>j
        counts=Counter(u%mod for u in freq)
        groups=defaultdict(list)
        for v in counts:groups[v%nextmod].append(v)
        C=defaultdict(complex)
        for u in freq:C[u%nextmod]+=coeff[u]*val(b,u,mod)
        y=rng.randrange(nextmod)
        assert abs(sum(c*val(y,u,nextmod) for u,c in C.items())-
                   sum(c*val((b+(y<<j))<<(l*j),u,q) for u,c in coeff.items()))<1e-8
        new={}
        for W,w in wt.items():
            largest=max(groups[W],key=counts.get)
            phase=val(b,largest,mod)
            result+=w/phase*C[W]
            for v in groups[W]:
                if v!=largest:
                    new[v]=w*(1-val(b,v,mod)/phase)
                    assert counts[v]*2**(D-l)<=M
        wt=new
    assert not wt
    assert abs(result-sum(coeff.values()))<1e-8
    return M
if __name__=='__main__':
    for N,l,j in [(22,0,2),(28,1,2),(28,0,3),(37,1,3)]:
        check_distribution(N,l,j)
    vals=[reconstruct(28,2,rng.randrange(1,10),rng.randrange(1,180)) for _ in range(500)]
    print('complex reconstructions',len(vals),'multiplicities',min(vals),max(vals))
