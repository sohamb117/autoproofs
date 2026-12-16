"""Exact bounds for the circular projection survival horizons."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from check_projection import logs,H,end

B=F("1.58496250072")
assert B<logs(F(3))[0]<logs(F(3))[1]<B+F(1,10**11)

def collision(i,n):
    # Lower bound 1-(n-i)/n log2(1+2^(-i/(n-i))).
    l,r=0,10**12
    while l+1<r:
        a=(l+r)//2
        if a**(n-i)*2**i >= (10**12)**(n-i):r=a
        else:l=a
    return 1-F(n-i,n)*logs(1+F(r,10**12))[1]

def certificate(enhanced):
    p=[360999,353457,345091,335766,325320,313555,300232,285057,267679,247681,224589,197909,167249,132586,94857,56966,24769,5554]
    if enhanced:p[:11]=[415078,409598,402324,392393,378340,357525,324801,269545,0,0,198116]
    t=F(0)
    total=F('.499999')
    assert H(total)<1-F(1,10**18)
    previous=F(1,2)
    entropy=0
    gaps=[]
    margins=[]
    for i,y in enumerate(p,1):
        if not y: continue
        u=F(y,10**6)
        assert 0<u<previous
        previous=u
        R=B*i/20
        total+=(R-t)*u
        entropy+=(R-t)*H(u)
        bound=collision(i,20)
        if enhanced and i<=8:
            bound=F(i,20)+(1-1/B)*F(20-i,20)*collision(i,20-i)
        gaps.append(bound-entropy)
        margins.append(total-(1+R)/3)
        margins.append(total-(R-t)*end(u)-(1+t)/3)
        t=R
    target=F('2.504' if enhanced else '2.460')
    margins.append(total-target/3)
    print('horizon',float(target),'min entropy slack',float(min(gaps)),'min count slack',float(min(margins)))
    assert min(gaps)>F(3,10**7)
    assert min(margins)>F(1,20000)
    # Pinsker loss for past deficit 1e-18 and k/d >= .049.
    v=F(4,10**9)
    assert v**2*2*F('.049')>F(1,10**18)
    assert H(v)+v<F(2,10**7)

def examples():
    hits=wraps=multi=0
    for f in range(4,11):
        for L in (0,1,4,9,12,17):
            for r in range(max(2,f-2),2*f):
                groups=defaultdict(list)
                for z in range(2**f):
                    x=1+3**L*z
                    w=[]
                    for _ in range(f):
                        w.append(x%2)
                        x+=x//2
                    groups[x%2**r].append(w)
                C={tuple(i-j for i,j in zip(a,b)) for group in groups.values() for a,b in product(group,repeat=2)}
                mass=sum(F(1,2**sum(i!=0 for i in w)) for w in C)
                assert sum(len(g)**2 for g in groups.values())<=2**f*mass
                for a in range(1,f):
                    for s in range(f):
                        P={tuple(w[(s+i)%f] for i in range(a,f)) for w in C}
                        if len(P)!=len(C):break
                    else:
                        hits+=1
                        wraps+=a>1
                        multi+=(a>f/2 and len(C)>1)
                        # Hölder bound with a rational upper enclosure
                        n=f-a
                        l,u=0,10**6
                        while l+1<u:
                            x=(l+u)//2
                            if x**n*2**a>=10**(6*n):u=x
                            else:l=x
                        assert mass<=(1+F(u,10**6))**n
    print('small circular tests, wrapping, nontrivial beyond half:',hits,wraps,multi)
    assert wraps and multi
if __name__=='__main__':
    certificate(True)
    certificate(False)
    examples()
