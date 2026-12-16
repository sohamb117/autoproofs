"""Produce certified lower values of 10^6 f(x) for nearest grid cells."""
from fractions import Fraction as F
from math import factorial
D=4096
def atan_bounds(d):
    terms=[F((-1)**j,d**(2*j+1)*(2*j+1)) for j in range(17)]
    return sum(terms[:-1]),sum(terms)

def grid():
    # pi=16 atan(1/5)-4 atan(1/239).
    a,b=atan_bounds(5)
    c,d=atan_bounds(239)
    pi=F(31415926536,10**10)
    assert pi-F(1,10**10)<16*a-4*d<16*b-4*c<pi
    error=F(9,4)*(F(1,10**10)+pi**25/factorial(25))+F(51,10)/(2*D)
    assert 10**6*error<624
    out=[]
    for j in range(D):
        x=pi*j/D
        terms=[F(1)]
        for k in range(1,25):
            terms.append(terms[-1]*x/k)
        v=sum(y*(-1)**(k//2)*(F(5,4) if k%2 else 1) for k,y in enumerate(terms))
        out.append(round(v*10**6))
    return [s*y-625 for s in [1,-1] for y in out]

if __name__=='__main__':
    print(*grid())
