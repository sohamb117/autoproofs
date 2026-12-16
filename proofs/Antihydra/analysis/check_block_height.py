"""Finite diagnostics of the binary block construction. Uses exact cost cuts at powers of two."""
from math import gcd,log2
from itertools import product
from fractions import Fraction as F

def C(w):
    z=0
    for i,x in enumerate(w):
        z=3*z+((1+x)<<i)
    return z

def choices(w,l,b):
    h=len(w)
    assert b<l<h
    A=C(w[:l])*3**(h-l); D=C(w)
    assert D%3
    for u in range(1<<b):
        z=sum(2**i*3**(h-i-1) for i in range(b) if (u>>i)&1)
        X=A-z; Y=D-X
        assert 0<X<D and X+Y==D
        yield X,Y,D,gcd(D,X)

def small():
    count=0
    for k in range(5,10):
        for w in product([0,1],repeat=k):
            l=k-1;b=k-2
            r=list(choices(w,l,b))
            assert len({F(x,d) for x,y,d,g in r})==2**b
            for p in [2,5,7,11,13,17,19,23]:
                a=p
                while a<=3**b*p:
                    s=0
                    while s<b and 3**(s+1)<=a:s+=1
                    if p==2:s=min(b,a.bit_length()-1)
                    assert sum(x%a==0 for x,y,d,g in r)<=2**(b-s)
                    a*=p
            count+=1
    print('binary words tested',count)

def diagnostic(L):
    n=1<<L
    x=7;w=bytearray();o=0
    for i in range(n):
        t=x&1;w.append(t);o+=t
        assert 3*o>=i+1
        x+=x//2+t
    def reaches(l,k,c):
        # (3/2)^l 2^k >= 2^(c*L/200)
        return 3**(200*l) >= 1<<(c*L+200*(l-k))
    j=0;blocks=[];b=29*L//100
    while j<n:
        k=l=0;cut=0
        while l+j<n and not reaches(l,k,198):
            k+=w[j+l];l+=1
            if not cut and reaches(l,k,99):cut=l
        if not reaches(l,k,198):break
        assert b<cut<l
        blocks.append((tuple(w[j:j+l]),cut))
        j+=l
    m=len(blocks); cache={};H=0;lo=0
    for W,cut in blocks:
        if W not in cache:
            h=sorted(log2(d//g) for _,_,d,g in choices(W,cut,b))
            cache[W]=(h[-1],h[len(h)//2])
        s,t=cache[W];H+=s;lo+=t
    print('orbit',n,'odd',o,'blocks',m,'distinct',len(cache),'bits',b,
          'best height / m log m',round(H/(m*log2(m)),6),
          'half-grid lower ratio',round(lo/(m*log2(m)),6))
if __name__=='__main__':
    small()
    for l in [12,16,18]:diagnostic(l)

def product_test(X,r):
    from itertools import combinations
    from collections import defaultdict
    from math import prod
    primes=[i for i in range(X//2+1,X+1) if all(i%k for k in range(2,int(i**.5)+1))]
    Q=1<<(X**(r-1)).bit_length()
    bins=defaultdict(list)
    for a in combinations(primes,r):
        p=prod(a); bins[p%Q].append(p)
    vals=set()
    for row in bins.values():
        for a,b in combinations(sorted(row),2):
            assert gcd(a,b)==1 and (b-a)%Q==0 and (b-a)//Q<X
            vals.add((a,b))
    assert vals
    print('product test',X,r,'coprime pairs',len(vals))

if __name__=='__main__':
    product_test(1000,2)
    product_test(1000,3)
