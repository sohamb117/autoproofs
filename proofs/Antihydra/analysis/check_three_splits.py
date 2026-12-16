"""Exact rank and orbit checks. No dependencies outside Python."""
from itertools import combinations, product
from math import prod, factorial
from fractions import Fraction as F

def det(rows):
    a=[r[:] for r in rows]
    last=1
    sign=1
    for i in range(len(a)-1):
        if not a[i][i]:
            j=next(j for j in range(i+1,len(a)) if a[j][i])
            a[i],a[j]=a[j],a[i]
            sign=-sign
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                a[j][k],rem=divmod(a[j][k]*a[i][i]-a[j][i]*a[i][k],last)
                assert rem==0
        last=a[i][i]
    return sign*a[-1][-1]

def v(n):
    assert n
    return (abs(n)&-abs(n)).bit_length()-1

def check(pairs):
    rows=[]
    expected=0
    m=len(pairs)
    for r,(S,Y) in enumerate(reversed(pairs)):
        assert all(v(y)>=v(S)+3 for y in Y)
        ys=Y[:2] if r==0 else Y
        for y in ys[1:]:
            rows.append([(S-y)**j+y**j-(S-Y[0])**j-Y[0]**j for j in range(2,2*m+1)])
        expected+=sum(v(x-y) for x,y in combinations(ys,2))
        if r==0:expected+=v(S)
        else:expected+=(4*r)*v(S)-1
    expected+=v(factorial(2*m))
    assert v(det(rows))==expected

def getpairs():
    d=7
    marks=[]
    for i in range(170):
        if d%2:marks.append(i)
        d=(3*d+d%2)//2
    J=marks[-1]
    atoms=[2**i*3**(J-i) for i in marks]
    seed=7*3**(J+1)
    assert (seed+sum(atoms))%(1<<170)==0
    pairs=[]
    for i in range(0,len(atoms),12):
        row=atoms[i:i+12]
        S=sum(row)
        Y=[65*sum(row[j:]) for j in (4,5,6)] if len(row)>=10 else [S*t for t in (8,16,24)]
        pairs.append((65*S,Y))
    return seed*65,pairs

seed,pairs=getpairs()
count=0
for m in range(1, min(len(pairs),5)+1):
    for subset in combinations(pairs,m):
        check(subset)
        count+=1
for choices in product(range(3),repeat=len(pairs)):
    x=[seed]
    for (S,Y),i in zip(pairs,choices):
        x.extend([S-Y[i],Y[i]])
    assert len(x)==len(set(x))
    assert sum(x)==seed+sum(S for S,Y in pairs)
    assert prod(sum(x)*y-seed*sum(x) for y in x)==0

# Weighted power-sum monomials at degree q-1, power sum 1 held constant.
def parts(n,j=2):
    yield ()
    for t in range(j,n+1):
        for p in parts(n-t,t):yield (t,)+p
def rank(m):
    P=1000003
    basis={}
    cols=list(parts(2*m))
    for choice in product(range(3),repeat=m):
        x=[seed]
        for (S,Y),i in zip(pairs[:m],choice):x.extend([S-Y[i],Y[i]])
        ps={j:sum(pow(y,j,P) for y in x)%P for j in range(2,2*m+1)}
        row=[prod(ps[j] for j in p)%P for p in cols]
        for i,c in enumerate(row):
            if not c:continue
            if i not in basis:
                basis[i]=[b*pow(c,-1,P)%P for b in row]
                break
            row=[(a-c*b)%P for a,b in zip(row,basis[i])]
    assert len(basis)==len(cols)
    return len(cols)

assert F(9183,10000)+F(2,3*4096)<F(97,100)*(1-F(16*12,4096))-F(3,4096)
assert 3**100000 < 2**158497
print('pairs',len(pairs),'determinants',count,'choices',3**len(pairs))
print('symmetric ranks', [rank(m) for m in range(1,min(6,len(pairs))+1)])

from math import comb
for m in range(4,25,4):
    A=1<<((m**10-1).bit_length())
    U=[comb(m,i)*A**i for i in range(m+1)]
    assert sum(U)==(1+A)**m
    block=[(sum(U[i:i+4]),[sum(U[i+t:i+4]) for t in (1,2,3)]) for i in range(1,m,4)]
    check(block)
    for i in range(1,m+1):
        for d in range(min(3,m-i+1)):
            num=F(sum(U[i:i+d+1])*prod(range(i+1,i+d+1)),U[i])
            assert num.denominator==1 and num<=(d+1)*(m*A)**d
print('binomial families through m=24 passed')
