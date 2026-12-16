"""Checks for reverse_gaps.md. No finite test establishes the asymptotic theorem."""
from math import prod,comb,gcd,log,pi,cos,sin,sqrt
from itertools import combinations
from fractions import Fraction as F

def code(u,b,L,m,s,t):
    # indices m-t through m-s, with t>s, normalized by 2**(m-i)
    old=None
    digits=[]
    for i in range(m-t,m-s+1):
        M=1<<(m-i)
        v=(-u*pow(b*3**(L+i+1),-1,M)+M//2)%M-M//2
        if old is not None:
            j,k=divmod(old-3*v,M)
            assert not k and abs(j)<=2
            digits.append(j)
        old=v
    return tuple(digits)
total=0
for m in [42,71]:
    for b in (1,7,-37):
        for s in (5,8,11):
            t=(272*s+99)//100
            assert 3**(t-s)>2**t
            # checking full residue set, stronger than needed here
            assert len({code(i,b,4,m,s,t) for i in range(1<<s)})==1<<s
            total+=1<<s
print('distinct codes checked',total)
# Exact forward/reverse counts using the seed inversion, two signs of b.
for L,m in [(4,12),(4,15),(4,18)]:
    h=6
    k=(m-h)//3
    for b in (7,-5):
        Z=set()
        for ones in combinations(range(m),k):
            if not all(3*sum(j>=m-i for j in ones)<i for i in range(1,m+1)):continue
            word=[1,1,1,0]+[int(i in ones) for i in range(m)]
            Q=1<<(L+m)
            d=-sum((1<<i)*pow(3,-1-i,Q)*w for i,w in enumerate(word))%Q
            z=(d-7)//(1<<L)*pow(b,-1,1<<m)%(1<<m)
            x=7+b*z*(1<<L)
            a=1
            for v in word:
                assert a>0 and x%2==v
                a+=3*v-1
                x=(3*x+v)//2
            assert a==0
            Z.add(z)
        assert len(Z)*m==h*comb(m,k)
        print('first-hit count',m,b,len(Z))

# Rational upper bounds on the phases, using the sine Taylor lower bound.
for n,bound in [(33332,5804),(11109,9470),(7405,9763),(4936,9895),(3290,9954),(20000,8340),(15000,9050),(12000,9390)]:
    x=F(314159,100000)*F(n,100000)
    lower=x-x**3/6+x**5/120-x**7/5040
    assert 1-4*F(33,100)*F(67,100)*lower**2<F(bound,10000)**2
assert prod([5804,9470,9763,9895,9954])<529*10**17
assert (1-1/2.72-.0002)*log(3)/log(2)>1.0019
assert -.999*log(.531)>.631
assert (.631-log(2.72)/log(5))*.8/log(2.72)>.0074
# Reverse pair row bounds, including both boundary rows.
for p in [.33,.332,.3333,1/3-1e-9]:
    rho=(p+sqrt(p*p+4*p*(1-p)))/(2*(1-p))
    W=lambda y:sum(rho**i for i in range(y+5))
    for y in range(1,16):
        assert abs((1-p)*W(y+1)+p*W(y-2)-W(y))<1e-10
        for u in range(101):
            z=u/200
            row=(1-p)**2*W(y+2)
            if y>=5:row+=p*p*W(y-4)
            if y>=3:row+=2*p*(1-p)*cos(pi*z)*W(y-1)
            if y==2:row+=p*(1-p)*W(y-1)
            assert row/W(y)<=1-z*z/2+1e-12
print('phase, rate, harmonic and pair inequalities passed')
