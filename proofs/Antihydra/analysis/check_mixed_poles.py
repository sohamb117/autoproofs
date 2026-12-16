"""Small exact tests for mixed_poles.md. No asymptotic inputs are tested."""
from check_denominator import val, shift
from math import factorial
from fractions import Fraction as F

def primitive():
    # Q=(X-1)^a Y^d+Y^l+(X-1)^c. Low derivative is a unit.
    count=0
    for p in (2,3,5,7):
        for d in range(2,8):
            for l in range(1,d):
                for e in (1,3,6):
                    for a in (1,9):
                        X=1+p**e
                        for y in (p,p**4):
                            coef=[(X-1)**3]+[0]*d
                            coef[l]=1
                            coef[d]=(X-1)**a
                            jets=shift(coef,y)
                            v=[val(u*factorial(k),p) for k,u in enumerate(jets)]
                            assert v[l]==val(factorial(l),p)
                            assert l*max(x-z for x,z in zip(v,v[1:]))>=v[0]-v[l]
                            count+=1
    return count

def contacts():
    # Q=T^d, V=(X-1)^a and T=Y-X^s. At a good prime test P near this fiber.
    count=improve=transfer=0
    for p in (11,13,17):
        for d in range(1,5):
            for a in range(1,6):
                for u in (1,2,4):
                    for excess in (-1,0,1,4):
                        # P(T)=(X-1)^(a+d*u+excess)+T^g*(X-1)^h
                        for g in range(1,6):
                            for h in (0,a,a+d*u):
                                coef=[p**(a+d*u+excess)]+[0]*(g-1)+[p**h]
                                t=p**u
                                if excess<0:
                                    # Force cancellation at the sample and keep every derivative nonzero.
                                    coef[0]=p**(a+d*u)-p**h*t**g
                                    if not coef[0]:continue
                                jets=shift(coef,t)
                                orders=[val(z*factorial(k),p) for k,z in enumerate(jets)]
                                if orders[0]<a+d*u:continue
                                count+=1
                                if max(x-y for x,y in zip(orders,orders[1:]))>u:
                                    improve+=1
                                else:
                                    assert val(coef[0],p)>=orders[0]>=a+1
                                    transfer+=1
    assert improve and transfer
    return count,improve,transfer

def homogeneous():
    # For a weighted homogeneous rational formula, test diagonal Euler.
    # X^n g(Y/X^s) with g(t)=t^k can agree on the diagonal only if n=1+(s-1)k.
    count=0
    for s in range(2,11):
        for k in range(-6,10):
            n=1+(s-1)*k
            for x in map(F,(2,3,7)):
                assert x**n*(x/x**s)**k==x
                dx=(n-s*k)*x**(n-s*k-1)*x**k
                dy=k*x**(n-s*k)*x**(k-1)
                assert dx+s*dy==n and (dy==1)==(k==1)==(n==s)
                count+=1
    return count

if __name__=='__main__':
    print('primitive derivative cases',primitive())
    print('contact cases, gain, transfer',contacts())
    print('weighted diagonal cases',homogeneous())
