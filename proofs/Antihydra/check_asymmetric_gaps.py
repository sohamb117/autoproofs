"""Integer and rational certificate for AsymmetricGaps.md, Python 3."""
from fractions import Fraction as Rat
from math import isqrt, comb, gcd

# a,b,c, then 1000*g, 1000*alpha, 1000*sigma, 10^5*t, 1000*p, 1000*r
ROWS = [
    (36,27,73,162,3339,5,17555,1287,1527),
    (46,31,69,174,3562,19,16430,1339,1494),
    (17,8,17,406,4407,34,13295,1365,1400),
]
N0=8_000_000

def primes(a,b,c,g):
    d=b+c
    H=10**6//d
    assert H*d==10**6
    s=a+b+c
    total=0
    for k in range(1,121):
        w=[a,b,c]
        counts=[i*k//s for i in w]
        if sum(counts)!=k-2:continue
        lo=max(Rat(i,j+1) for i,j in zip(w,counts))
        hi=Rat(s,k)
        assert Rat(s,k+1)<=lo<hi and H*lo>1
        # upper bound 1/sqrt(hi*H)
        inv=Rat(10**8,isqrt(10**16*hi.numerator*H//hi.denominator))
        assert inv**2*hi*H>=1
        eta=max(Rat(213,10**6),Rat(2072,1000)*inv)
        total+=max(0,(1-eta)*hi-Rat(1000213,10**6)*lo)
    assert total>Rat(694,1000)*d*g
    return float(total/(Rat(694,1000)*d))

def integral(a,b,c,is_error):
    # (u^i (1-u)^j (1-ku/9)^l)^h
    i,j,k,l=(a,c,1,b) if is_error else (b,c,8,a)
    def D(x):
        return i*(1-x)*(9-k*x)-j*x*(9-k*x)-l*k*x*(1-x)
    lo,hi=Rat(0),Rat(1)
    for _ in range(32):
        mid=(lo+hi)/2
        if D(mid)>0:lo=mid
        else: hi=mid
    assert D(lo)>0>=D(hi)
    return hi**i*(1-lo)**j*(1-k*lo/9)**l

def bound(a,b,c,g,alpha,sigma):
    d=b+c
    s=a+b+c
    K=Rat(s**s,a**a*b**b*c**c)
    for is_error,target,den in [(True,alpha,8**d*9**a),(False,sigma,9**b)]:
        product=K*integral(a,b,c,is_error)/den
        # Compare with a dyadic upper bound before clearing the denominator 1000.
        power=int(1000*d*(target-g))
        assert power==1000*d*(target-g)
        value=product*2**(max(0,power//1000)+80)
        upper=int(value)+1
        assert upper**1000*2**max(0,power) < 2**(1000*(max(0,power//1000)+80)+max(0,-power))

def small(a,b,c,h):
    A,B,C=a*h,b*h,c*h
    m,n=B+C+1,A+B+1
    co=[comb(A+C-i,C)*comb(B+i,i) for i in range(A+1)]
    G=gcd(*co)
    Q=(-1)**C*sum(t*9**(A-i) for i,t in enumerate(co))
    P=sum((-1)**(C+i)*9**(C-i)*comb(A+B+C+1,i)*comb(A+C-i,A) for i in range(C+1))
    E=sum((-1)**i*9**(B-i)*comb(A+i,i)*comb(A+B+C+1,A+C+1+i) for i in range(B+1))
    assert E==9**n*P-8**m*Q>0
    assert P%G==Q%G==E%G==0 and (-1)**h*Q>0

def check():
    x=Rat(694,1000)
    # Exp(x)>2 by the degree-5 Taylor lower polynomial.
    from math import factorial
    assert sum(x**j/factorial(j) for j in range(6))>2
    assert 3**200<2**317
    assert (8*N0)**100000 < 2**N0
    prev=Rat(15851,10000)
    for a,b,c,g,aa,ss,tt,pp,rr in ROWS:
        g,alpha,sigma,t,p,r=[Rat(z,k) for z,k in zip([g,aa,ss,tt,pp,rr],[1000,1000,1000,10**5,1000,1000])]
        d=b+c
        assert c%2==1
        print((a,b,c), 'g lower bound',primes(a,b,c,g))
        bound(a,b,c,g,alpha,sigma)
        for h in (1,2):small(a,b,c,h)
        assert t*N0-2*d>10**6
        assert (a+b+c)*t/d+Rat(1,N0)<1
        assert 2*Rat(a+b,d)*t+Rat(2,N0)<1-1/p
        assert 3*t+Rat(3,N0)<r-1
        assert alpha*(t-Rat(2*d,N0))>Rat(585,1000)+Rat(1,10000)+Rat(1,100000)
        assert sigma*(t-Rat(2*d,N0))>Rat(1,10000)+Rat(1,100000)
        assert prev*p<Rat(143,100)**2
        prev=r
    assert prev<=Rat(143,100)
    print("All rational bounds and small integral identities passed.")

if __name__=="__main__":check()
