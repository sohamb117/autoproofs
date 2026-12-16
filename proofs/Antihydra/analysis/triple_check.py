"""Exact integer tests for the triple-product reduction and finite Fourier checks."""
from forest_trace import forest, first, mass
from collections import Counter, defaultdict
import numpy as np
from math import sqrt

def split_test(N,A):
    # Group the forest leaves by the split-height of their full word.
    L=N//2; R=N-L; q=2**N
    # In odd dimension use the longer LEFT component for linearization.
    L,R=R,L
    rows=defaultdict(dict)
    cols=defaultdict(set)
    freq=Counter()
    inv3=pow(3,-1,q)
    for r in A:
        d=r; h=1; u=0
        for j in range(L):
            u=(u-(d&1)*(2**j)*pow(inv3,j+1,q))%q
            h+=3*(d&1)-1
            d+=(d+1)//2
        v=d%(1<<R)
        assert (u+(2**L)*pow(inv3,L,q)*v-r)%q==0
        rows[h][u]=pow(u,-1,1<<R)
        cols[h].add(v)
        freq[h]+=1
    limit=0
    for h,us in rows.items():
        assert len(us)*len(cols[h])==freq[h]
        assert max(Counter(us.values()).values())<=2**(L-R)
        # All legal suffixes end in at least three leaves. At fixed h the
        # fourth from the end is determined by the bit count and earlier bits.
        assert len({v%(1<<(R-4)) for v in cols[h]})==len(cols[h])
        limit+=sqrt(2**(L-4)*freq[h])
    return min(limit,len(A))

def run(N):
    q=2**N
    A=sorted(forest(N-4))
    M=len(A)
    assert M==mass(N-4)*2**(N-4)
    upper=split_test(N,A)
    g=np.fromiter((pow(5,k,q) for k in range(q//4)),dtype=np.int64)
    # Every residue in A is 7 modulo 16 and hence is -5^j.
    ix=np.empty(q,dtype=np.int64)
    ix[q-g]=np.arange(q//4)
    assert np.array_equal(q-g[ix[A]],A)
    v=np.zeros(q//4)
    v[ix[A]]=1
    spec=np.fft.fft(v)
    peak=max(abs(spec[1::2]))
    assert peak<=upper*(1+1e-10)
    conv=np.fft.ifft(spec**3)
    assert np.max(np.abs(conv-np.rint(conv.real)))<1e-4
    cnt=np.rint(conv.real).astype(np.int64)
    assert int(cnt.sum())==M**3
    diff=cnt-np.roll(cnt,q//8)
    diag=np.zeros_like(diff)
    diag[3*ix[A]%(q//4)]=1
    diag-=np.roll(diag,q//8)
    assert np.all((diff-diag)%3==0)
    if M<=200:
        triples=Counter(a*b*c%q for a in A for b in A for c in A)
        assert all(cnt[ix[r]]==z for r,z in triples.items())
    # Independent exact counting at the specified target.
    residues=set(A)
    inverses={c:pow(c,-1,q) for c in A}
    answer=0
    for a in A:
        b0=343*pow(a,-1,q)%q
        for c in A:
            y=b0*inverses[c]%q
            answer+=int(y in residues)-int((y^(q//2)) in residues)
    assert answer==diff[ix[343]]
    assert (answer%3==1)==(first(7,N)==N)
    # Sample primitive phases for the cubic trace, Fourier inversion at 343.
    cube=(spec**3).copy()
    cube[::2]=0
    assert abs(2*np.fft.ifft(cube)[ix[343]]-answer)<1e-4
    print(N,M,'peak/M',round(peak/M,5),'bound/M',round(upper/M,5),'D(343)',answer,'mod3',answer%3)

if __name__=='__main__':
    for N in range(10,23,3):
        run(N)
