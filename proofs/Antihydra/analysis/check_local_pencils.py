"""Test local height and lcm accounting only, without the Vojta assumption."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd,lcm,prod

def strip(v,p):
    while v%p==0:
        v//=p
    return v

def clean(v):
    return strip(strip(v,2),3)

def height(vector):
    den=lcm(*(x.denominator for x in vector))
    a=[int(v*den) for v in vector]
    return max(a)//gcd(*a)

beta=F(3,2)
d=[7]
q={}
D={}
r={}
Y={}
for i in range(1,41):
    w=d[-1]%2
    d.append((3*d[-1]+w)//2)
    q[i]=d[-1]+1-w
    D[i]=(q[i]<<i)-7*3**i
    Y[i]=q[i]/beta**i
    r[i]=(q[i]&-q[i]).bit_length()-1
    assert gcd(q[i],3)==gcd(D[i],6)==1 and 7<Y[i]<8

def check(S):
    T=S[-1]
    H=T-S[0]
    R=max(r[s]+s-T for s in S)
    assert 0<=sum(r[s] for s in S)-R<=H
    y=beta**T
    U=[y*Y[s] for s in S]
    V=[y*(Y[s]-7) for s in S]
    for u in U:
        c=u-d[T]
        assert abs(c)<=beta**H and (1<<H)%c.denominator==0
    L=lcm(*(clean(q[s]) for s in S))*lcm(*(clean(D[s]) for s in S))
    P=prod(clean(q[s]*D[s]) for s in S)
    assert P%L==0 and P<=L*3**(2*sum(j-i for i,j in combinations(S,2)))
    coords=[1/(y*v) for v in U+V]+[1/(u*v) for u in U for v in V]
    rhs=F(L*2**R*3**H,1)/beta**T/min(Y[s]-7 for s in S)
    assert height(coords)==rhs
    W=[u-8*y for u in U]
    pairs=[abs(1/(a*b)) for I,J in combinations([U,V,W,[y]],2) for a in I for b in J]
    L3=lcm(*(clean(3**s-D[s]) for s in S))
    P3=prod(clean(3**s-D[s]) for s in S)
    assert P3%L3==0 and P3<=L3*3**sum(j-i for i,j in combinations(S,2))
    loss=gcd(lcm(*(clean(q[s]) for s in S)),lcm(*(clean(D[s]) for s in S)),L3)
    if loss>1:
        from itertools import product
        remaining=loss
        for i,j,l in product(range(len(S)),repeat=3):
            if i==j==l: continue
            c=U[i]-8*U[j]+7*U[l]
            assert c and abs(c)<=16*beta**H and (1<<H)%c.denominator==0
            remaining//=gcd(remaining,c.numerator)
        assert remaining==1
    # Clear denominators by a common multiplier, then strip 2 and 3.
    common=lcm(*(v.denominator for v in pairs))
    assert clean(common)==L*L3//loss
    assert height(pairs)>=rhs*L3/loss
    return R>r[T],loss>1

count=extra=triple=0
for T in range(1,41):
    for k in range(5):
        for prev in combinations(range(max(1,T-8),T),k):
            a,b=check(prev+(T,))
            extra+=a
            triple+=b
            count+=1
print(triple,'with triple-prime loss;',count,'exact heights and lcm checks;',extra,'with earlier run extending past the final sample')
