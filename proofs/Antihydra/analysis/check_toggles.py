"""Integer certificate of the finite size inequalities in toggles.md."""
from math import comb
from bisect import bisect_left
from itertools import accumulate
from fractions import Fraction

assert 2**15849 < 3**10000 < 2**15850
# The close lower rational for log2(3/2) is unnecessary.
# All candidate costs in units 1/10000. Dictionary contains costs strictly below L.
entries=sorted((5849*i+10000*k,15850*i*comb(i-2,k-2))
               for i in range(2,173) for k in range(2,i+1)
               if 5849*i+10000*k<=1000000)
cost,bits=zip(*entries)
sums=list(accumulate(bits,initial=0))

def certificate(N,U):
    # N <= n <= U. A candidate L maximizes the margin.
    best=None
    for j in range(bisect_left(cost,(N.bit_length()-18)*10000),
                   bisect_left(cost,U.bit_length()*10000)):
        L=cost[j]
        S=sums[j]  # harmless extra terms at ties
        if 101*S>1000000*N: break
        Q=9183*U//(L-16350)+3
        shift=max(0,Q.bit_length()-12)
        b=(((Q>>shift)+1)**128).bit_length()+128*shift # log2 Q < b/128
        # q/n <= 9183/(L-16350)+3/N, slack in bits per input
        # .994 - (1.01 S/10000+9+b/128)/N - (b/128-3.44)*q/n
        D=L-16350
        slack=(994000*N-101*S-9000000)*128*D-1000000*b*D-(1000000*b-3440000*128)*(9183*N+3*D)
        if best is None or slack*best[1]>best[0]*D:best=slack,D,L
    assert best and best[0]>0,(N,U,best)
    return Fraction(best[0],128000000*N*best[1]),best[2]

if __name__=="__main__":
    N=10**6
    records=[]
    while N<2**100:
        U=N+N//64
        margin,L=certificate(N,U)
        assert margin>Fraction(1,1000)
        assert L>=146350
        assert (Fraction(9183,L-16350)+Fraction(3,N))*U.bit_length()<Fraction(3,2)
        records.append((margin,N,U,L))
        N=U+1
    a,n,u,l=min(records)
    print(len(records),"intervals to",N-1,"minimum slack",float(a),"at",n,u,"L",l/10000)
    for n in [10**6,2**26,2**38,2**60,2**80,2**99]:
        margin,L=certificate(n,n+n//64)
        print(n,L/10000,float(margin))
