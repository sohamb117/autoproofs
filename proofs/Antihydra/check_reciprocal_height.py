"""Rational comparisons and finite tests for ReciprocalHeight.md."""
from fractions import Fraction as Q
from math import gcd, lcm, prod, isqrt
from sympy import Matrix
import random
def constants():
    f=156000
    assert 394**2 < f
    assert 2**1584<3**1000<2**1585
    # Use sqrt(F)>394 and 1/F<1/156000.
    assert Q(1,16)-Q(2,394)>Q('.0574')
    assert Q('7.1')*(Q(1,9)-Q(2,f)-Q(1,16*394))>Q(7,9)+Q(1,f)
    assert Q('.584')*Q(2,9)>Q('.129')
    assert 7>2
    loss=Q('1.585')*Q('7.1')/256
    assert loss<Q('.044')
    assert Q('.584')*Q(2,9)-loss>Q('.085')
    assert 3+Q('.585')*f<Q('.5851')*f
    # log(2n)<log(sqrt F) < .0001F by monotonicity of log(F)/F
    assert f**5000<2**f
    assert Q('.0801')+Q('.044')<Q('.129')
    assert Q('.01')-Q(1,f)>Q('.00999')
    assert Q('.08')-Q(1,f)>Q('.07999')
    assert Q('.0001')/4+Q('.044')/32==Q('.0014')
    assert Q('.0014')<Q('.15')*Q('.00999')
    assert Q('.075')*Q('.0574')-Q('.5851')/394>Q('.0028')
    assert Q('.075')*Q('.6')*Q('.0574')-Q('.5851')/394>Q('.00109')
    t=Q('.129')*(Q('.0574')/4-Q(1,394))
    assert t-Q('.0101')/394>Q('.00149')
    assert t-Q('.0801')/394>Q('.00132')
    assert 1-Q(2,9)*(1-Q(1,f))<Q('.778')
    assert (Q('.75')*Q('.07999')-Q('.0014'))*Q('.0574')> (
        Q('.778')*Q('1.585')/394+Q('2.585')*(Q('.00007')+Q(1,394**3)))
    assert Q('.00132')+Q('.00007')*Q('2.584')>Q('.00150')
    assert Q(2,9)*(1-Q(1,f))>Q('.2222')
    S=(Q('.0574')/4-Q(1,394))*Q('.2222')
    assert S>Q('.00262')
    assert Q('.584')*S-Q('.0101')/394>Q('.00150')
    assert Q('1.584')*S-Q('.0101')/394>Q('.00413')
    assert Q(1,6)-Q(4,3*f)>Q('.1665')
    assert 1-Q('.1665')<Q('.834')
    assert Q(1,6)-Q(1,100)-Q(1,f)>Q('.1566')
    assert Q('.00045')-Q(1,f*f)>Q('.000449')
    assert Q('.01')-Q(1,f)>Q('.00999')
    assert Q('.1665')*Q('.00999')>Q('.00166')
    assert Q('.1566')*Q('.000449')>Q('.01')/f+Q('.834')*Q('.0001')*Q('1.585')/2
    assert Q('.584')*Q('.00166')-Q('.00045')-Q(1,f)>Q('.00051')
    assert Q('.00051')+Q('.00166')==Q('.00217')
    print('rational comparisons passed')

def valuation(n,p):
    assert n
    v=0
    if p==2:return (n&-n).bit_length()-1
    while n%p==0:
        n//=p
        v+=1
    return v

def without(n,p):return n//p**valuation(n,p)
def reduce_mod(q,m):
    return q.numerator*pow(q.denominator,-1,m)%m
def private(y):
    y=[without(a,3) for a in y]
    return [a//gcd(a,lcm(*y[:i],*y[i+1:])) for i,a in enumerate(y)]

def sample(f,idx,n):
    a=None
    keep=[]
    y=7
    j=0
    for i in range(f):
        if y%2:
            if idx==j:a,x=i,y
            if idx<j<=idx+n:keep.append((i,y))
            j+=1
        y=(3*y+1)//2
    assert a is not None and len(keep)==n
    m=y
    w=keep[-1][0]-a
    t=Q(2,3)
    b=[y*t**(i-a)-x for i,y in keep]
    G=[m*t**(f-i)/y for i,y in keep]
    T=[2**w/(x+z) for z in b]
    p=private([y for i,y in keep])
    assert all(0<v<1 and (v*3**w).denominator==1 for v in b)
    assert all(gcd(v.denominator,6)==1 for v in T)
    assert all(G[i]==m*t**(f-a)*T[i]/2**w for i in range(n))
    assert all(gcd(p[i],p[j])==1 for i in range(n) for j in range(i))
    assert all(pi*3**(n*w)>y for pi,(_,y) in zip(p,keep))
    rng=random.Random(12)
    for _ in range(20):
        c=[rng.randint(-100,100) for _ in keep]
        R=sum(v*h for v,h in zip(c,G))
        assert R
        D=without(without((R/m).denominator,3),2)
        assert D%prod(pi//gcd(pi,ci) for pi,ci in zip(p,c))==0
        k=next(j for j in range(n) if sum(v*z**j for v,z in zip(c,b)))
        assert 2*(3**w*x)**k*abs(R)>1
        assert x**k*abs(R)<2*n*100
    print('prefix checks passed',f,a,w,n)

def finite_collision():
    f=630
    n=8
    hits=[]
    m=7
    for i in range(f):
        if m%2:hits.append((i,m))
        m=(3*m+1)//2
    a,x=hits[-1-n]
    keep=hits[-n:]
    w=keep[-1][0]-a
    assert x>2*8*8*3**(w*n)
    t=Q(2,3)
    b=[y*t**(i-a)-x for i,y in keep]
    T=[2**w/(x+z) for z in b]
    # Small two-prime collision with a single vanishing moment
    E=1
    modulus=2**E*3**(f-a+E)
    residues=[reduce_mod(v,modulus) for v in T]
    # Build the congruence lattice after eliminating the last coefficient.
    ares=[v-residues[-1] for v in residues[:-1]]
    basis=[[int(i==j) for j in range(n-1)]+[1000*ares[i]] for i in range(n-1)]
    basis.append([0]*(n-1)+[1000*modulus])
    B=Matrix(basis).lll().tolist()
    v=next(b for b in B if b[-1]==0)
    d=list(map(int,v[:-1]))+[-int(sum(v[:-1]))]
    assert max(map(abs,d))<200
    assert sum(v*h for v,h in zip(d,residues))%modulus==0
    R=m*t**(f-a)*sum(q*z for q,z in zip(d,T))/2**w
    assert R and not sum(d)
    assert R.numerator%6==0
    assert abs(R)<Q(2*n*max(map(abs,d)),x)
    print('small modular-moment construction',a,f-a,w,d)
def pole_checks():
    hits=[]
    y=7
    for i in range(3000):
        if y%2:hits.append((i,y))
        y=(3*y+1)//2
    t=Q(2,3)
    for idx in ((705,),(700,701,706),(643,650,653,655),(763,765,768,769,772)):
        L=[t**hits[k][0]*hits[k][1] for k in idx]
        for r in range(len(idx)):
            c=[Q(1,1)/prod(L[i]-L[j] for j in range(r+1) if j!=i)
               for i in range(r+1)]
            den=lcm(*(z.denominator for z in c))
            c=[int(z*den) for z in c]
            divisor=gcd(*c)
            c=[z//divisor for z in c]
            assert all(sum(a*b**k for a,b in zip(c,L))==0 for k in range(r))
            assert sum(a*b**r for a,b in zip(c,L))
            S=sum(hits[j][0] for j in idx[:r])
            s0=hits[idx[0]-1][0]+1
            for C in (-39991,-81,-3,-1,1):
                Z=sum(a/(b-C) for a,b in zip(c,L))
                assert Z and abs(Z)*(7-C)**(r+1)<=sum(map(abs,c))*t**S
                assert gcd(Z.denominator,6)==1
                assert valuation(Z.numerator,2)>=S
                assert valuation(Z.numerator,3)>=s0
                assert Z.denominator*sum(map(abs,c))>=(7-C)**(r+1)*3**(S+s0)
    print('shifted reciprocal checks passed')

if __name__=='__main__':
    constants()
    for f,k,n in ((400,150,5),(920,350,8),(3700,1300,15)):
        sample(f,k,n)
    finite_collision()
    pole_checks()
