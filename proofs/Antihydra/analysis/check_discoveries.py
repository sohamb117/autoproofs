"""Test the prime condition by exact gcd removal. No factorization required."""
from math import gcd,isqrt,prod
import sys

def stripped(n,mask):
    # Remove every prime divisor common with mask, at full multiplicity.
    while True:
        g=gcd(n,mask)
        if g==1:return n
        n//=g

def run(N):
    d=[7]
    for _ in range(N):
        d.append((3*d[-1]+1)//2)
    seq=[d,[v+1 for v in d]]
    hits=[0,0]
    skipped=[[],[]]
    score=0
    minimum=(1,1)
    factorial=1
    for i in range(N):
        h=max(1,isqrt(16*i//25))
        start=max(0,i+1-h)
        if i>1:factorial*=i
        indicators=[]
        for j,z in enumerate(seq):
            n=z[i+1]
            recent=prod(v%n for v in z[start:i+1])
            rem=stripped(n,6*factorial*recent)
            hit=int(rem!=1)
            if i<40:
                # Independent trial division on the small inputs.
                factors=set()
                u=n
                p=2
                while p*p<=u:
                    while u%p==0:
                        factors.add(p)
                        u//=p
                    p+=1
                if u>1:factors.add(u)
                assert hit==any(p>max(3,i) and all(v%p for v in z[start:i+1]) for p in factors)
            indicators.append(hit)
            hits[j]+=hit
        # Compute the sufficient certificate exclusively from the prime tests.
        score+=3*indicators[0]-1
        if score<0:raise ValueError(('insufficient',i+1))
        if score*minimum[1]<minimum[0]*(i+1):minimum=(score,i+1)
        # Compare independently against actual parity and the endpoint identity.
        fresh=1-d[i]%2
        assert indicators[1-fresh]==0
        assert seq[fresh][i+1]==(3*d[i])//2+1
        if not indicators[fresh]:skipped[fresh].append(i)
        if i+1 in (160,1000,5000,N):
            print('N',i+1,'hits d,x',hits,'misses',list(map(len,skipped)),'certified balance',score,'actual',score+3*len(skipped[0]),flush=True)
    print('missed indices',skipped,'minimum certified score/N',minimum)
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 5000)

def check_forms(depth=14):
    # Check the nested intervals for every word, including unattained prefixes of 7.
    q=1<<depth
    for seed in range(q):
        d=seed+q
        t=d
        D=0
        ends=set()
        for s in range(depth):
            w=t%2
            M=3*t//2+1
            t=(3*t+w)//2
            old=D
            D=3*D+(w<<s)
            v=D+((1-w)<<(s+1))
            assert 3*old<v<3*(old+(1<<s))
            assert v%3 and v<3**(s+1)
            assert 3**(s+1)*d+v==2**(s+1)*M
            r=v*3**(depth-s-1)
            assert r not in ends
            ends.add(r)
    print('verified nested words',q,'forms',q*depth)
