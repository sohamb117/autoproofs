"""Exact finite checks of the cutoff arithmetic and frame descent."""
from fractions import Fraction as Q
from random import Random
from math import factorial
rng=Random(22091)

def check(D,B,t):
    H=0
    cap=2**(10*D*D)*(B+10*D)
    for i in range(D):
        A=B+H+(D-1).bit_length()+1
        assert A<cap
        assert D*H+B+D.bit_length()+(factorial(D)*D).bit_length()<3*cap
        H+=4**D*(D+1)**2*(2+A)+1
        assert H+B+10*D <= 2**(4*D*(i+1))*(B+10*D)
    J=(16*(3*D+1))**(3*D+70)*128*(t+1)**6*(2*(t+1)).bit_length()**7
    return J.bit_length(),(J+2+(cap+5).bit_length()).bit_length()

def frame(rows):
    piv={}
    selected=[]
    for u in reversed(range(len(rows))):
        count=0
        for j,row in enumerate(rows[u]):
            v=list(map(Q,row))
            for p,w in piv.items():
                if v[p]:
                    v=[a-v[p]*b for a,b in zip(v,w)]
            if any(v):
                p=next(i for i,x in enumerate(v) if x)
                piv[p]=[x/v[p] for x in v]
                count+=1
            else:
                assert j!=0
        selected.append(count)
    return selected

def trial():
    L=rng.randrange(2,7)
    k=rng.randrange(1,5)
    r=L+rng.randrange(0,L*k+1)
    rows=[]
    for u in range(L):
        lead=[int(i==u) for i in range(r)]
        rows.append([lead]+[[rng.randrange(-2,3) if i>=L or i>u else 0 for i in range(r)] for _ in range(k)])
    alt=[]
    for u in range(L):
        first=list(rows[u][0])
        for v in range(u,L):
            for row in rows[v][int(u==v):]:
                c=rng.randrange(-2,3)
                first=[x+c*y for x,y in zip(first,row)]
        alt.append([first]+rows[u][1:])
    assert frame(rows)==frame(alt)

assert 3**200<2**317
assert 1-Q(317,200)*Q(3,5)-Q(5,105)>=Q(1,1000)
print('bits of J and upper bound for log2 C',check(420,20*6**3,1680000))
for D in (100,128,256):
    W=2**(100*D**2)
    B=20*D**2*W
    assert W*W>6*2**(10*D**2)*(B+10*D)
    check(D,B,100*D)
for _ in range(400):
    trial()
print('400 frame comparisons passed')

from itertools import combinations
from math import comb

def residue(w):
    n=len(w)
    M=1<<n
    a=-sum(v*2**i*pow(3,-i-1,M) for i,v in enumerate(w))*pow(7,-1,M)%M
    d=7*a
    for v in w:
        assert d%2==v
        d=(3*d+v)//2
    return a

for j in range(7):
    n=3*j+1
    wins=0
    for ones in combinations(range(n),j):
        w=[int(i in ones) for i in range(n)]
        s=[0]
        for v in w:s.append(s[-1]+3*v-1)
        t=s.index(min(s[:-1]))
        v=w[t:]+w[:t]
        u=0
        for bit in v:
            assert u>=0
            u+=3*bit-1
        assert u==-1
        if t==0:
            wins+=1
            if j:assert residue(w)%2==1
    assert wins*n==comb(n,j)
print('ballot counts and multiplier reconstruction passed through length 19')
