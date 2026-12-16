"""Exact checks of individual estimates in prediction_budget.md."""
from fractions import Fraction as F
from math import gcd
from check_ratio_exclusion import v

def prime_powers():
    tests=0
    for p in (5,7,11,13,17,19,23):
        for pole in range(1,18):
            for extra in (0,1,5):
                c=v(F(28),p)
                h=10*pole-c+extra
                x=p**h
                y=p**(h-pole)
                t=F(y,x)
                z=x*t**8*(36-63*t+28*t*t)
                assert v(z,p)==extra
                assert v(x,p)+v(y,p)-1>=h+8*pole-c
                tests+=1
    return tests

def orbit(seed,n):
    d=[seed]
    for _ in range(n):d.append((3*d[-1]+1)//2)
    a=F(2,3)
    U=[x*a**i for i,x in enumerate(d)]
    cnt=0
    for w in range(1,n):
        if d[w]%2==0: continue
        L=1+max(k for k in range(w) if d[k]%2)
        assert v(U[w],3)==-L and v(U[w],2)==w
        assert v(F(d[w]),3)==w-L
        assert U[w].numerator==2**w*(d[w]//3**(w-L))
        for m in range(w+1,n+1):
            assert a**w/3<=U[m]-U[w]<=a**w
            cnt+=1
    return cnt

def bounds():
    hi=F(1585,1000)
    assert 3**1000<2**1585 and 3**10000>2**15849
    assert 4*hi-6==F(34,100)
    assert F(9,20)*(10-6*hi)>F(22,100)
    assert F(34,100)/F(15849,10000)<F(215,1000)
    assert F(22,100)*5>F(34,100)
    assert F(4,10)*F(15849,10000)>F(34,100)
    count=0
    for p in range(1,121):
        for r in range(0,80):
            for l in (0,1,7):
                # j=i+p, I=i-l, 10D=8p+l+2-r.
                i=150
                j=i+p
                I=i-l
                D=F(8*p+l+2-r,10)
                J=I+D
                x=hi*l
                assert hi*J-j-(hi-1)*i==(F(4,5)*hi-1)*p-F(9,10)*x+hi*(2-r)/10
                count+=1
    return count

if __name__=='__main__':
    print('local valuations',prime_powers())
    print('ordered orbit pairs',sum(orbit(s,100) for s in (7,21,105,315)))
    print('budget identities',bounds())

def general():
    count=0
    b=F(1585,1000)
    alpha=b-1
    for H in range(2,51):
        for s in range(2,H+1):
            for m in range(1,H-s+2):
                c=(b*m/H-1)*(s-1)
                gamma=-c+alpha*(1-F(2,H))
                M=-H*gamma/2
                assert H*(alpha-c)==2*alpha-2*M
                x,r=F(1,7),F(1,9)
                delta=(H*(alpha-c)+b*r-x)/(2*H)
                total=c-(H-1)*x/H-(H-2)*delta-b*r/H
                assert total+(x+b*r)/2==M
                if (H,s,m)==(36,3,29):
                    assert M==12*b-19 and alpha-2*M>=F(545,1000)
                count+=1
    return count
if __name__=='__main__':
    print('general coefficient checks',general())
