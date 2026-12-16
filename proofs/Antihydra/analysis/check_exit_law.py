"""Exact rational checks of the window, likelihood ratio and decision threshold."""
from fractions import Fraction as Q
from math import comb, factorial
beta=Q(3,2)
def direct(d,y,n):
    x=d+y
    U=y
    V=1-y
    for _ in range(n):
        r=(x+1)%2-1
        if abs(r)>=Q(2,3):return None
        R=(1-beta*abs(r))/(1-abs(r))
        if r<0:U*=R
        else:V*=R
        x*=beta
    return U,V

def endpoint(d,n):
    e=0
    for _ in range(n):
        e+=d%2
        d=(3*d+1)//2
    return d,e

def cdf(u):
    return sum(comb(13,j)*u**j*(1-u)**(13-j) for j in range(7,14))

def test():
    assert cdf(Q(3,5))==Q('0.7711560474624')
    assert cdf(Q(2,5))==1-cdf(Q(3,5))
    checks=0
    for n in range(1,11):
        classes=set()
        for d in range(2**n):
            y0=d;e0=0;word=0
            for j in range(n):
                e0+=y0%2
                word|=(y0%2)<<j
                y0=(3*y0+1)//2
            classes.add(word)
            for t in (Q(1,5),Q(1,2),Q(4,5)):
                y=(y0+t)/beta**n-d
                assert 0<y<1
                U,V=direct(d,y,n)
                assert U==t/beta**(n-e0)
                assert V==(1-t)/beta**e0
                assert (U*V)**6/beta**n==(t*(1-t))**6/beta**(7*n)
                if n%3==1 and t==Q(1,2):
                    assert (V/U<beta**((n-1)//3))==(3*e0>=n)
                checks+=1
        assert len(classes)==2**n
    for d in (7,21):
        n=4
        x,e=endpoint(d,n)
        threshold=beta**((n-1)//3)
        prob=1-cdf(1/(1+threshold/beta**(n-2*e)))
        print('seed',d,'probability',float(prob),'endpoint',x)
        # Positive interior separated from outside using points off the boundaries.
        for i in range(1,2000):
            y=Q(i,2001)
            if any(((d+y)*beta**j*3).denominator==1 for j in range(n+1)): continue
            assert (direct(d,y,n) is not None)==(x<(d+y)*beta**n<x+1)
    # Coefficient estimates for positive Fourier laws
    assert Q(3,2)*Q(5,8)**4>Q(22,100)
    assert Q(1,4)-Q(708,1000)/Q(314,100)>Q(24,1000)
    assert Q(22,100)*Q(24,1000)>Q(20,10000)
    assert Q(9,2)*(Q(12,5)+Q(30,25))+6*(Q(1,6)+Q(6,36))<20
    print('interior triples',checks,'beta integral',Q(factorial(6)**2,factorial(13)))
if __name__=='__main__':test()
