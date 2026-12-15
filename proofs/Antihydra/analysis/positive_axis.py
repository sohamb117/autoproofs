"""Positive-axis comparison. No assertion of a lower bound as x tends to zero."""
from fractions import Fraction as R
from math import factorial
from weighted_energy import orbit

beta=R(3,2)
t=1/beta

def exp_upper(s):
    # Positive Taylor polynomial for exp(s) bounds its reciprocal above.
    assert s>=0
    d=h=R(1)
    for j in range(1,21):
        h=h*s/j
        d+=h
    return 1/d

def upper():
    # At a first failure the sum of 3u-1 to F is -1. Terms before
    # F give at most -1 + sum_{k>=1}(1-exp(-t^k)), since H t^F < 8.
    # The future contributes <= 2 sum_{k>=0} exp(-26/27 beta^k).
    assert 39*t**4/8==R(26,27)
    pre=-1+t/(1-t)-t**2/(2*(1-t**2))+t**3/(6*(1-t**3))
    a=R(26,27)
    s=a*beta**7
    post=2*sum(exp_upper(a*beta**k) for k in range(7))
    post+=2*exp_upper(s)/(1-exp_upper(s/2))
    assert pre+post<R(9,4)
    print('failure bound rounded upward', -(-(10**6*(pre+post))//1)/10**6)

# Directed integer intervals for the two real-axis values, even if
# the numerator is much smaller than either value.
D=10**110
def exp_bounds(z):
    assert z>=0
    # Argument reduction to [0,1]. Round every operation outward.
    k=0
    while z>1:
        z/=2
        k+=1
    lo=hi=v=w=D
    for j in range(1,80):
        v=v*z.numerator//(z.denominator*j)
        w=-((-w*z.numerator)//(z.denominator*j))
        if j%2:lo-=w;hi-=v
        else:lo+=v;hi+=w
    hi+=-(-D//factorial(80))
    for _ in range(k):
        lo=lo*lo//D
        hi=-(-hi*hi//D)
    return lo,hi

def g_bounds(a,F):
    x=t**F/a
    y=a-1
    l=h=m=n=0
    while t*x*y<300:
        i,j=exp_bounds(x*y)
        u,v=exp_bounds(t*x*y)
        l+=i;h+=j
        m+=u;n+=v
        y=(3*y+1)//2
    # Both remaining sums <= exp(-300)/(1-exp(-150)).
    assert D*exp_upper(10)**30/(1-exp_upper(10)**15)<1
    h+=1;n+=1
    i,j=exp_bounds(t*x*(a-1))
    p,q=exp_bounds(x/3)
    assert D>q
    vals=[R(3*N,V) for N in (l-n+i,h-m+j) for V in (D-q,D-p)]
    return min(vals)-R(h,D),max(vals)-R(l,D)

def compare(a,F,word):
    Y,K=orbit(a,F)
    assert min(3*k-i for i,k in enumerate(K[:-1]))>=0
    H=Y[-1];x=t**F/a
    assert H<<F == (a-1)*3**F + sum(((y&1)<<i)*3**(F-1-i) for i,y in enumerate(Y[:-1]))
    assert H*x<1
    if a==8:
        assert Y[0]==7 and Y[4]==39 and H*x>=R(26,27)
    else:
        assert ''.join(str(y%2) for y in Y[:-1])==word and 3*K[-1]==F-1
    l,h=g_bounds(a,F)
    assert h-l<R(1,10**12)
    # This is a diagnostic, with no assumption about the sign at a normal prefix.
    print('a,F,credit',a,F,3*K[-1]-F,'G enclosure, trillionths',
          l*10**12//1,-(-h*10**12//1))
if __name__=='__main__':
    upper()
    for seed,F,word in ((6,4,'1000'),(10,7,'1010000'),(30,10,'1001100000'),(8,400,'')):
        compare(seed,F,word)
