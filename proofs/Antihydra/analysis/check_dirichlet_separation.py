"""Exact group identities and numerical reconstruction for the multiplicative test."""
from check_all_frequencies import branch
from random import Random
from cmath import exp
from math import tau
rng=Random(9)
def gindex(a,N):
    k=0
    for i in range(N-4):
        if pow(17,k,1<<(5+i))!=a%(1<<(5+i)):k+=1<<i
    assert pow(17,k,1<<N)==a%(1<<N)
    return k

def val(z,u,q):
    return exp(1j*tau*((z*u)%q)/q)

def reconstruct_group(n,j,B,S):
    q=1<<n
    freq=rng.sample(range(q),S)
    coeff={u:complex(rng.randint(-5,5),rng.randint(-5,5)) for u in freq}
    M=max(sum(a%(1<<B)==v%(1<<B) for a in freq) for v in freq)
    D=M.bit_length()
    assert n-j*D>=B
    wt={u%(q>>(D*j)):1 for u in freq}
    result=0j
    for l in reversed(range(D)):
        b,_=branch(n+4,l,j)
        a=1+(b<<(4+l*j))
        phaseindex=gindex(a,n+4)
        assert phaseindex%(1<<(l*j))==0
        mod=q>>(l*j)
        nextmod=mod>>j
        size={}
        C={}
        for u in freq:
            size[u%mod]=size.get(u%mod,0)+1
            C[u%nextmod]=C.get(u%nextmod,0)+coeff[u]*val(phaseindex,u,q)
        y=rng.randrange(nextmod)
        z=a+(y<<(4+(l+1)*j))
        idx=gindex(z,n+4)
        assert (idx-phaseindex)%(1<<((l+1)*j))==0
        assert abs(sum(c*val(idx-phaseindex,u,q) for u,c in C.items())-
                   sum(c*val(idx,u,q) for u,c in coeff.items()))<1e-8
        new={}
        for W,w in wt.items():
            children=[v for v in size if v%nextmod==W]
            largest=max(children,key=size.get)
            phase=val(phaseindex,largest,q)
            result+=w/phase*C[W]
            for v in children:
                if v!=largest:
                    new[v]=w*(1-val(phaseindex,v,q)/phase)
                    assert size[v]*2**(D-l)<=M
        wt=new
    assert not wt
    assert abs(result-sum(coeff.values()))<1e-8
    return M

if __name__=='__main__':
    assert 3**10000>2**15849
    for c in range(9,51):
        for L in range(4,c):
            r=(c-L)//2
            s=L+r
            Q=1<<c
            a=1+16*rng.randrange(Q//16)
            def index(y):
                return gindex(a+(y<<s),c)
            k=(index(1)-index(0))%(Q//16)
            assert k%(1<<(s-4))==0 and (k>>(s-4))%2
            for y in [2,3,11,1234567]:
                assert (index(y)-index(0)-k*y)%(Q//16)==0
    print('linearization checks passed')
    vals=[reconstruct_group(28,2,rng.randrange(1,10),rng.randrange(1,140)) for _ in range(300)]
    print('multiplicative reconstructions',len(vals),'multiplicities',min(vals),max(vals))
