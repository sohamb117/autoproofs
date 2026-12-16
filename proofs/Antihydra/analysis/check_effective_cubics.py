"""Exact algebra checks for partial fractions and the local degree bounds."""
from itertools import product
from math import prod,gcd,lcm
def offsets(w,A):
    h=len(w)
    b=set()
    D=0
    for i in range(h+1):
        b.update((D+2**i*j)*3**(h-i) for j in A)
        if i<h:D=3*D+2**i*w[i]
    return sorted(b)
def exponents(b,h):
    r=len(b)
    H=h+1
    B=20*3**h
    assert r<=3*H and max(b)-min(b)<=B and max(map(abs,b))<=B
    ds=[prod(y-x for y in b if x!=y) for x in b]
    C=lcm(*ds)
    ms=[C//d for d in ds]
    assert gcd(*ms)==1
    D=sum(v for v in ms if v>0)
    assert all(sum(m*x**j for m,x in zip(ms,b))==0 for j in range(r-1))
    assert abs(sum(m*x**(r-1) for m,x in zip(ms,b)))==C
    assert D>=r-1 and D.bit_length()<=24*H**3
    return D,ms
def coeffs(b,m):
    f=[1]
    for x,v in zip(b,m):
        for _ in range(v):
            f=[y+x*z for y,z in zip(f+[0],[0]+f)]
    return f
def small(b,h):
    D,m=exponents(b,h)
    if D>500:return False
    f=coeffs(b,m)
    g=coeffs(b,[-v for v in m])
    r=len(b)
    assert f[:r-1]==g[:r-1] and f[r-1]!=g[r-1]
    Delta=prod(x-y for x in b for y in b if x>y)
    for x in [31,517,100003]:
        U=prod((x+s)**v for s,v in zip(b,m) if v>0)
        V=prod((x+s)**(-v) for s,v in zip(b,m) if v<0)
        assert U!=V
        assert pow(Delta,D,gcd(U,V))==0
        assert abs(U-V)<=2*21**D*x**(D-r+1)
    return True
for h in range(1,10):
    largest=0
    for w in product([0,1],repeat=h):
        for A in ((4,6,9),(-3,-5,-8)):
            b=offsets(w,A)
            D,m=exponents(b,h)
            largest=max(largest,D.bit_length())
    print(h,'maximum exponent sum bit length',largest)
print('expanded pairs',sum(small(b,1) for n in range(2,6) for b in __import__('itertools').combinations(range(-4,5),n)))
