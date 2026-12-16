"""Integer upper bounds on a single harmonic, for the actual shifted seed seven."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial,ceil
N=10**6
S=10**8
M=14
G=4096

@lru_cache(None)
def power(n):
    return 3**n

def orbit(x,n):
    if n<=48:
        v=[]
        for _ in range(n):
            v.append(x&1)
            x=(3*x+1)//2
        return x,bytes(v)
    m=n//2
    a,v=orbit(x% (1<<m),m)
    b,w=orbit(a+power(m)*(x>>m),n-m)
    return b,v+w

def table():
    # cos(pi t)+5/4 sin(pi t), t=j/G, using a rational pi enclosure.
    pi=F(31415926536,10**10)
    bound=F(9,4)*(F(1,10**10)+pi**25/factorial(25))
    a=[]
    for j in range(G+1):
        x=pi*j/G
        terms=[F(1)]
        for k in range(1,25):terms.append(terms[-1]*x/k)
        v=sum(z*(-1)**(k//2)*(F(5,4) if k%2 else 1) for k,z in enumerate(terms))
        a.append(round(S*v))
    # q in a cylinder of length M differs from selected grid by <= radius.
    radius=F(2,3)**M/2+F(1,2*G)
    error=1+ceil(S*(bound+F(51,10)*radius))
    out=[]
    for code in range(1<<M):
        v=power(M)
        for i in range(M-1,-1,-1):
            v=(v+power(M)*((code>>i)&1))*2//3
        # v/(2*3^M) is the center, from q_M=1/2.
        j=(G*v+power(M))//(2*power(M))
        out.append((1-2*(code&1))*a[j])
    return out,error

def main():
    a,err=table()
    bits=orbit(7,N+M)[1]
    code=sum(bits[i]<<i for i in range(M))
    total=e=0
    last=last_half=0
    best=0
    sums=[0]
    for n in range(1,N+1):
        e+=bits[n-1]
        assert 3*e>=n
        total+=a[code]
        sums.append(total)
        code=(code>>1)+(bits[n+M-1]<<(M-1))
        if 1000*(total+n*err+7*S)>=539*n*S:last=n
        j=n//2
        upper=total-sums[j]+(n-j)*err
        if 1000*(upper+7*S)>=539*(n-j)*S:last_half=n
        if n>=100000:best=max(best,(1000000*upper+(n-j)*S-1)//((n-j)*S))
    print('odd',e,'sum',total,'scale',S,'error per term',err)
    print('last inconclusive prefix, half, half mean upper ppm from 100000',last,last_half,best)
    assert last<100000 and last_half<100000 and best<539000

if __name__=='__main__':main()
