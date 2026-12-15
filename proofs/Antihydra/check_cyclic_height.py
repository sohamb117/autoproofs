"""Integer comparisons and checks for CyclicHeight.md."""
from fractions import Fraction as R
from math import prod
import random

def bounds():
    f = 156000
    assert 2**1584 < 3**1000 < 2**1585
    assert (4*f)**8000 < 2**f
    assert 108**40000 < 2**(37*f)
    assert R('.625')*R('1.585')+R('.008')+R('.00045') == R('.999075')
    assert R('.363')*R('1.585')+R('.008')+R('.00045')+R('.000125') == R('.58393')
    assert R('.008')-R(1,f)>R('.00799')
    assert R('.625')-R('.363')+R(1,f)<R('.26201')
    assert R('.025')*R('.00799')>R('.6')*R('.000125')+R('.26201')*R('.00045')
    assert R('.625')*R('.00799') > R('.57')*(R('.00799')+R('.000125')+R('.00045'))
    t=R(2,3)
    assert prod(1-t**i for i in range(1,9))*(1-3*t**9)>R(1,27)
    assert 3**10000 > 2**15846
    assert R('.365')*R('1.585')+R('.006')==R('.584525')
    assert R('.2577')*R('1.585')+R('.006')+R('.585')==R('.9994545')
    assert 2048*3**f < 4**f
    assert 3072 < 2**12 and 12*2000000<1091*f
    assert R('.9877')-(R(5,f)+R('.570')*R('.000125'))/R('.00599')>R('.970')
    assert 3**6309 < 2**10000
    assert R('.3691') + R(3,f) + 3*max(R(32,f),R(64,2*5*7*11*13*17))/2 < R('.3697')

def orbit():
    y=7
    b=0
    for i in range(156000):
        b+=3*(y%2)-1
        y=(3*y+1)//2
        assert b>=0
    return b

def identities():
    rng=random.Random(8)
    t=R(2,3)
    def ev(v):return sum(x*t**i for i,x in enumerate(v))
    for k in range(130):
        n=1
        p=[0]*(k+1)
        for j in range(k,0,-1):
            p[j],=[x for x in [-1,0,1] if (n-x*2**j)%3==0]
            n=(n-p[j]*2**j)//3
        p[0]=n
        assert abs(n)<=1 and ev(p)==R(1,3**k)
    for f in (8,11,16,35,39,71,100,149):
        y=7
        u=[]
        for i in range(f):
            u.append(y%2)
            y=(3*y+1)//2
        a=5*f//8
        q=[rng.randrange(-25,26) for _ in range(a+1)]
        p=[0]*(f+a+1)
        for i,x in enumerate(u):
            for j,w in enumerate(q):
                p[i+j+1]+=x*w
        for r,s in ((1,1),(1,-1),(13,5),(-6,7)):
            h=2*(r*y-7*s)
            D=r*3**f-s*2**f
            v=[s*p[i]+(r*p[f+i] if i<=a else 0) for i in range(f)]
            for i in range(f):
                assert v[i]==sum((s if j<i else r)*u[(i-j-1)%f]*w for j,w in enumerate(q))
            left=3**a*(h*ev(q)-ev(v))
            assert left==D*R(1,3**(f-a))*(2*y*ev(q)-ev(p[f:]))
            assert (3**(f-1-a)*left)%D==0
if __name__=="__main__":
    bounds()
    identities()
    print("Bounds and sample cyclic identities passed. Credit at 156000 =",orbit())
