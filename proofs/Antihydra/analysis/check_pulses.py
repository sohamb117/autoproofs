"""Integer certificate of the finite size inequalities in pulses.md."""
from math import comb
from bisect import bisect_left
from itertools import accumulate
from fractions import Fraction

assert 2**15849 < 3**10000 < 2**15850
# The close lower rational for log2(3/2) is unnecessary.
# All candidate costs in units 1/10000. Dictionary contains costs strictly below L.
entries=sorted((5849*i+10000*k,(15850*i+2500)*comb(i-2,k-2))
               for i in range(2,344) for k in range(2,i+1)
               if 5849*i+10000*k<=2000000)
cost,bits=zip(*entries)
sums=list(accumulate(bits,initial=0))

def certificate(N,U):
    # N <= n <= U. A candidate L maximizes the margin.
    e=5 if N<2**100 else 2
    best=None
    for j in range(bisect_left(cost,max(123000,(N.bit_length()-18)*10000)),
                   bisect_left(cost,U.bit_length()*10000)):
        L=cost[j]
        S=sums[j]  # harmless extra terms at ties
        if 404*S>1000000*N: break
        Q=9183*U//(L-23775)+3
        shift=max(0,Q.bit_length()-12)
        b=(((Q>>shift)+1)**128).bit_length()+128*shift # log2 Q < b/128
        # q/n <= 9183/(L-23775)+3/N, slack in bits per input
        # .994 - (4.04 S/10000+800+b/128)/N - (b/128-1.44-e)*q/n
        D=L-23775
        slack=(994000*N-404*S-800000000)*128*D-1000000*b*D-(1000000*b-(1440000+e*1000000)*128)*(9183*N+3*D)
        if best is None or slack*best[1]>best[0]*D:best=slack,D,L
        if slack*1000>128000000*N*D*2:break
    assert best and best[0]>0,(N,U,best)
    return Fraction(best[0],128000000*N*best[1]),best[2]

if __name__=="__main__":
    N=10**6
    records=[]
    while N<2**200:
        U=N+N//64
        U=min(U,2**100-1 if N<2**100 else 2**200-1)
        margin,L=certificate(N,U)
        assert margin>Fraction(1,1000)
        assert L>=123000
        assert (Fraction(9183,L-23775)+Fraction(3,N))*U.bit_length()<Fraction(2)
        records.append((margin,N,U,L))
        N=U+1
    a,n,u,l=min(records)
    print(len(records),"intervals to",N-1,"minimum slack",float(a),"at",n,u,"L",l/10000)
    for n in [10**6,2**26,2**38,2**60,2**80,2**99]:
        margin,L=certificate(n,n+n//64)
        print(n,L/10000,float(margin))
