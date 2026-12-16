"""Finite tests of the local accounting and small-degree classification."""
from math import gcd
from fractions import Fraction as F
from check_curve_radical import support, primes

def triples(seed,n):
    U=[F(seed)]
    x=seed
    for i in range(1,n+1):
        x=(3*x+1)//2
        U.append(F(2,3)**i*x)
    tests=lost=0
    for i in range(1,n):
        for j in range(i+1,n):
            for N in range(j+1,n+1):
                X,Y,Z=U[i],U[j],U[N]
                if not X<Y<Z:continue
                t,z=Y/X,Z/X
                scale=t.denominator*z.denominator//gcd(t.denominator,z.denominator)
                a,b,c=scale,int(scale*t),int(scale*z)
                assert gcd(gcd(a,b),c)==1
                contacts=support(X/7)|support(X/7-1)|primes(a)|primes(b-a)|primes(c-b)|primes(c)
                target=support(X-7)|support(Y-X)|support(Z-Y)|support(Z)
                cross=gcd(X.numerator,z.denominator)
                assert contacts-target<=primes(cross)
                assert max(a,b,c)*X.numerator>=Z.numerator*cross
                # Height minus removed projective content.
                assert max(a,b,c)*gcd(gcd(int(X*Z.denominator),int(Y*Z.denominator)),Z.numerator)==Z.numerator
                tests+=1
                lost+=bool(contacts-target)
    return tests,lost

def branches():
    out=[]
    # k=K/i <= kmax, K>=J>=i and I<=i. At f unspecified use f=d first.
    for d in (1,2,3):
        for c in range(1,d):
            for h in range(c+1,d+1):
                for A in range(1,d-h+1):
                    for B in range(A,d+1):
                        p=F(h,c)-1
                        kmax=1+p*B/A
                        for f in range(1,d+1):
                            # necessary gap <= 0 somewhere
                            def gap(k,b):
                                return (b-1)/c+p/A+b*(k-1)/f-2*(b*k-1)/d
                            bound=min(gap(k,b) for k in (1,kmax) for b in (F(15849,10000),F(1585,1000)))
                            if bound<=0:out.append((d,c,h,A,B,f))
    assert out==[(3,1,2,1,3,3)]
    return out

def cubic():
    count=0
    for den in range(1,50):
        for num in range(1,100):
            C=F(num,den)
            assert C*C+6*C-3!=0
            v=F(103,100)
            t=v**3-C*v*(v-1)**2
            assert t-1==(v-1)*((1-C)*v**2+(1+C)*v+1)
            count+=1
    return count
if __name__=='__main__':
    print(branches(),cubic())
    print(tuple(map(sum,zip(*(triples(seed,24) for seed in (7,21,105,315))))))
