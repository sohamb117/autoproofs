"""Exact certificate of dispersion after a prescribed prefix. Standard Python."""
from math import comb
from fractions import Fraction as Q

def separate(m,r,l):
    # A basis of {(u,v): u == 3^m v mod 2^(r+l)}.
    modulus=1<<(r+l)
    bound=3**l
    a=pow(3,m,modulus)
    x,s=modulus,0
    y,t=a,1
    while y>=bound:
        k,rem=divmod(x,y)
        x,s,y,t=y,t,rem,s-k*t
    assert x>=bound>y>=0 and s*t<=0
    assert (x-a*s)%modulus==(y-a*t)%modulus==0
    assert abs(x*t-y*s)==modulus
    return abs(t)>=1<<l,abs(t).bit_length()-1-l

def binom_tail(d,k):
    term=total=1
    for i in range(1,k+1):
        term=term*(d-i+1)//i
        total+=term
    return total

def certificate(L,d,r,l,minimum,z):
    ok,bits=separate(L+d,r,l)
    assert ok
    # If at least 'minimum' evens occur in the free d bits, the next
    # s bits of a violating word contain at most floor((d+s-1)/3)-minimum.
    # Chernoff: possible r-words <= 2^(r-s)*(1+z)^s / z^floor(...).
    # Use the continuous threshold to make the maximum occur at s=r.
    assert 0<z<1 and (1+z)**3>=8*z
    a=(d+r+2)//3-minimum
    assert a>=0
    early=binom_tail(d,minimum-1)
    late=Q(1<< (d-l))*r*(1+z)**r/z**a
    total=early+(late.numerator+late.denominator-1)//late.denominator
    saving=d-total.bit_length()
    return bits,saving

def brute():
    for m in range(2,13):
        for l in range(1,m+1):
            for r in range(1,12):
                if 3**l>=2**(r+l): continue
                want=all(min(w,2**(r+l)-w)>=3**l for v in range(1,1<<l)
                         for w in (3**m*v%2**(r+l),))
                assert separate(m,r,l)[0]==want
    print('Lattice test matched exhaustive small rectangles')

if __name__=='__main__':
    brute()
    for L in (0,10**6,2**38,2**100,10**100):
        d=16384
        bits,saving=certificate(L,d,3*d//4,7680,(47*d+99)//100,Q(9,50))
        print('L =',L,'lattice margin bits',bits,'saving bits >=',saving)
        assert saving>=40
