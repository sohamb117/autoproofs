"""Integer checks for the mixed bases and the orbit inputs of PrefixProducts.md."""
from math import prod, isqrt

def log_floor_3(n):
    a,b=0,n.bit_length()
    while b-a>1:
        k=(a+b)//2
        if 3**k<=n:a=k
        else:b=k
    return a

def test(f, pairs):
    d=3**f-2**f
    l=(32*f-1).bit_length()
    lam=isqrt(f*l-1)+1
    H=2**lam
    heights={}
    wanted=set(x for pair in pairs for x in pair)
    y=7
    for i in range(f+1):
        if i in wanted:heights[i]=y
        y=(3*y+1)//2
    h=[2*(heights[n]-heights[m]) for n,m in pairs]
    assert min(h)>=3*H and 3*H*prod(h)<=d
    c=[log_floor_3(x//H) for x in h]+[log_floor_3(d//(H*prod(h)))]
    r=len(c)
    assert all(H*3**a<=x<H*3**(a+1) for a,x in zip(c,h+[d//prod(h)]))
    assert f-1-r*(lam+1)<sum(c)<f
    assert sum((x-1)*prod(h[:i]) for i,x in enumerate(h))+(H*3**c[-1]-1)*prod(h)==H*3**c[-1]*prod(h)-1<d
    assert sum(c)*lam>(f-(2*r+2)*lam)*(lam+(r+1)*l)
    print(f,r,c,f-(2*r+2)*lam)

def primitive():
    for f in (21,43,64):
        d=3**f-2**f
        t=2*pow(3,-1,d)%d
        assert pow(t,f,d)==1
        y=7
        value=14
        for i in range(f):
            value=(value*pow(t,-1,d)+y%2)%d
            y=(3*y+1)//2
            assert (value-2*y)%d==0

if __name__=='__main__':
    primitive()
    test(156000,[(140000,139999),(141000,3000)])
    test(156000,[(68000+i,67999+i) for i in range(5)])
