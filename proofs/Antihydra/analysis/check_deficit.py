"""Exact arithmetic for the first possible deficient polynomial."""
from fractions import Fraction as F
from math import comb,gcd
from itertools import product

def mul(a,b):
    p=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):p[i+j]+=x*y
    return p

def shift(a):
    return [sum(x*comb(i,j) for i,x in enumerate(a) if i>=j) for j in range(len(a))]

def val(n,p):
    assert n
    e=0
    while n%p==0:e+=1;n//=p
    return e

def candidates():
    A=[]
    for H in range(2,7):
        for s in range(3,H+1,2):
            for m in range(2,H-s+2):
                if 3**m>2**H:A.append((H,s,m))
    assert A==[(6,3,4)]
    g=[0,0,0,10,-15,6]
    assert [i*x for i,x in enumerate(g) if i]==mul([0,0,30],[1,-2,1])
    assert shift(g)==[1,0,0,10,15,6]
    return A

def suffixes(n):
    M=3**n
    blocks={sum(w[k]*pow(3,k,M)*pow(2,-k,M) for k in range(n))%M:w
            for w in ((1,)+bits for bits in product((0,1),repeat=n-1))}
    assert len(blocks)==2**(n-1)
    sixth={}
    for b in blocks:sixth[pow(b,6,M)]=sixth.get(pow(b,6,M),0)+1
    counts=[0]*len(blocks)
    hits=[]
    for l,a in enumerate(blocks):
        for c,q in sixth.items():
            z=(4*c*pow(a,-5,M))%M
            if z in blocks:
                counts[l]+=q
                hits.append((blocks[a],blocks[z]))
    if n>=2:assert all(a[1]==1 and z[1]==0 for a,z in hits)
    return sum(x>0 for x in counts),sum(counts)

def arithmetic():
    count=0
    for A in range(1,26,2):
        if A%3==0:continue
        for j in range(1,9):
            for D in range(2,8):
                for b in (1,5,7,11):
                    B=2**j*b
                    M=A*3**D
                    z=10*B**4*M**2-15*B**5*M+6*B**6
                    assert val(z,3)==1
                    if j>=2:assert val(z,2)==4*j+1
                    assert F(z,M**6)==sum(F(c)*F(B,M)**i for i,c in enumerate((0,0,0,0,10,-15,6)))
                    count+=1
    return count

if __name__=='__main__':
    print(candidates(),arithmetic())
    for n in (2,3,4,6,8,10):
        print(n,suffixes(n))

def split_test(l):
    n=2*l
    M=3**n
    h=3**l
    base=3*pow(2,-1,M)%M
    def words(k):
        return [sum(w[i]*pow(base,i,M) for i in range(k))%M for w in product((0,1),repeat=k)]
    W=words(l)
    low=[x for x in W if x%3==1]
    H={x%h for x in W}
    assert len(H)==2**l
    from collections import Counter
    diff=Counter((x-y)%h for x in H for y in H)
    assert len(diff)==h and sum(v*v for v in diff.values())==6**l
    B=1+base**2%M
    slopes=Counter((-20*pow(B,6,h)*pow(x,-6,h))%h for x in low)
    assert max(slopes.values())<=3
    for x in low:
        for w in W:
            a=(x+pow(base,l,M)*w)%M
            assert (4*B**6*pow(a,-5,M)-4*B**6*pow(x,-5,M)+20*B**6*pow(x,-6,M)*pow(base,l,M)*w)%M==0
    return len(low)*len(W)

if __name__=='__main__':
    print('linearizations',sum(split_test(l) for l in range(1,9)))
    assert 3**10<2**16

if __name__=='__main__':
    from collections import Counter
    for d in range(1,10):
        bins=Counter(next(k for k,c in enumerate(w) if c) for w in product((-1,0,1),repeat=d) if any(w))
        assert all(bins[k]==2*3**(d-k-1) for k in range(d))
    assert 3**5<2**8
    for l in range(1,2001):
        assert 3**(l+2*(l//8))<=2**(2*l)
    print('valuation bins and exponent checks passed')
