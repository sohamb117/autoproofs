"""Cross-check all_levels.md using direct enumeration of exact first-hit residues."""
from forest_trace import forest,first
from collections import Counter
from fractions import Fraction as Q
from math import comb, sqrt
import numpy as np

def prob(m,h):
    if m==0: return Q(h==0)
    if h<=0 or h>m or (m-h)%3: return Q(0)
    k=(m-h)//3
    return Q(h*comb(m,k)*2**(m-k),m*3**m)

count=0
for n in range(10,26,3):
    A=list(forest(n-4))
    for j in range(4,n+1):
        q=2**j
        bins=Counter(x%q for x in A)
        seen=set()
        for x in bins:
            h=6; ones=0; y=x
            for i in range(j):
                if i>=4:
                    ones+=y&1; h+=3*(y&1)-1
                y+=(y+1)//2
            if h not in seen:
                p=Q(2**(j-4-ones),3**(j-4))*prob(n-j,h)/prob(n-4,6)
                assert p==Q(bins[x],len(A))
                seen.add(h)
            count+=1
        if 8<=j<=19:
            v=np.zeros(q//4)
            u=q-1
            for k in range(q//4):
                v[k]=bins[u]/len(A)
                u=u*5%q
            spec=np.fft.fft(v)
            bound=sqrt((2*j+2)*2**((j+1)//2)*np.dot(v,v))
            assert max(abs(spec[1::2]))<=bound+1e-12
            assert 2*sum(abs(spec[1::2])**3)<=bound*(q//2)*np.dot(v,v)+1e-10
r=next(forest(6))
a,b,c=[r*pow(17,k,1024)%1024 for k in [1,1,-2]]
assert first(r,10)==10 and (a*b*c-r**3)%1024==0 and all(first(x,10) is None for x in [a,b,c])
print('Scanned',count,'nonempty prefix classes, with mass checks by height. Fourier and support tests passed.')
