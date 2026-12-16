"""Finite tests of gapped binary transfers, without any abc assumption."""
from itertools import product

from collections import Counter
def primes(n):
    p=[]
    for i in range(2,n):
        if all(i%a for a in p if a*a<=i):p.append(i)
    return p
def phase():
    count=0
    for p in primes(200):
        if p<5:continue
        for a,b in [(3,1),(5,2),(7,3)]:
            g=b+1
            L=p.bit_length()+2*g+2
            powers=[pow(2*pow(3,-1,p),i,p) for i in range(L)]
            for start in range(a):
                vals=[x for i,x in enumerate(powers) if (i+start)%a>=b]
                for h in range(1,p):
                    assert any(4*3**g*min(x*h%p,-x*h%p)>=p for x in vals)
                    count+=1
    print('frequency tests',count)
def sample():
    n=31
    x=7;w=[]
    for _ in range(n):
        w.append(x%2)
        x=(3*x+x%2)//2
    J=n-1-w[::-1].index(1)
    H=(x//3**(n-1-J))<<n
    M=[2**i*3**(J-i) for i in range(J+1)]
    starts=[0,2,7,12,17,22,J+1]
    groups=[sum((1+w[i])*M[i] for i in range(l,r)) for l,r in zip(starts,starts[1:])]
    groups[0]+=6*3**(J+1)
    groups[-1]+=2**(J+1)
    S=set()
    for mask in product((0,1),repeat=12):
        G=groups[:]
        for j in range(1,5):
            i=starts[j]
            T=w[i]*M[i]+sum(mask[3*(j-1)+k]*M[i+k+1] for k in range(3))
            G[j]-=T;G[j-1]+=T
        A=G[0];B=G[2]+G[4];Y=G[1]+G[3]+G[5]
        assert A+B+Y==H and min(G)>0
        assert (A+B)%3**(J-21)==0
        S.add(Y)
    assert len(S)==4096
    # 8 consecutive positions with 6 free digits (3..5 and 8..10
    # have six free digits in positions 3..10).
    for p in [6563,6571,6577,6581]:
        assert max(Counter(y%p for y in S).values())<=64
    print('mask values',len(S))
if __name__=='__main__':phase();sample()
