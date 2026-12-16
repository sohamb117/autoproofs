"""Exact frequency and path tests, with numerical checks of pair norms."""
from math import cos, pi, exp, log, comb
from itertools import product
from collections import defaultdict
def t(N,i,u):
    M=1<<(N-i)
    return (u*pow(7*3**(i+2),-1,M)+M//2)%M-M//2
def code(N,i,l,u):
    v=[t(N,r,u) for r in range(i,i+l+1)]
    e=[]
    for r in range(l):
        a,b=divmod(v[r]-3*v[r+1],1<<(N-i-r-1))
        assert not b and abs(a)<=2
        e.append(a)
    return tuple(e)
def check(N,L):
    Q=1<<(N-L)
    hits=defaultdict(list)
    for a in range(1,1<<N,2):
        d=7*a
        w=[]
        h=1
        for i in range(N):
            v=d%2
            w.append(v)
            h+=3*v-1
            d=(3*d+v)//2
            if not h:break
        if len(w)!=N or h:continue
        hits[tuple(w[:L])].append(a)
        for u in [1,2,7,-13]:
            assert (a*u+sum(v*2**i*u*pow(7*3**(i+1),-1,1<<N) for i,v in enumerate(w)))%(1<<N)==0
            for i in range(L,N-1):
                assert (t(N,i,u)-u*(pow(7*3**(i+1),-1,Q)-2*pow(7*3**(i+2),-1,Q)))%(1<<(N-i))==0
    for p,A in hits.items():
        h=1+3*sum(p)-L
        assert len(A)*(N-L)==h*comb(N-L,(N-L-h)//3)
    return sum(map(len,hits.values()))
print('first failures',[(N,check(N,3)) for N in (7,10,13,16)])
for r in range(1,25):
    for j in range(101):
        x=j/200
        row=sum((r+3+3*(a+b)-2)*(1 if a else 2)*(1 if b else 2)*(cos(pi*x) if a!=b and r>1 else 1)
                for a,b in product(range(2),repeat=2) if r+3*a>1 and r+3*(a+b)>2)/(9*(r+3))
        assert row<=1-4/9*(1-cos(pi*x))+1e-12<=exp(-16*x*x/9)+1e-12
assert (400-log(4))/(2*log(64))>47
assert 8/225*45>=1.6-1e-12
# Shorter blocks exercise genuine collisions and the determinant.
pairs=collisions=0
for i in range(4,13):
    for l in range(2,10):
        bad=[]
        for N in range(i+l+8,i+l+90):
            words={}
            for u in range(-8,9):
                key=code(N,i,l,u)
                if key in words:
                    v=words[key]
                    b=u-v
                    num=7*3**(i+2)*(t(N,i,u)-t(N,i,v))-b
                    A,rem=divmod(num,1<<(N-i))
                    assert not rem and 0<abs(A)<=8*3**(i+2)
                    assert (b+(A<<(N-i)))%3**(i+2+l)==0
                    for n,c,C in bad:
                        s=N-n
                        det=2**s*A*c-C*b
                        assert det%3**(i+2+l)==0
                        if (2**s+1)*8*16<3**l:
                            assert det==0
                            pairs+=1
                    bad.append((N,b,A))
                    collisions+=1
                    break
                words[key]=u
print('pair norms passed, collisions and forced zero determinants',collisions,pairs)
# Force paired congruences without forming integers with N digits.
i,l=5,9
P=7*3**(i+l+2)
for n in range(40,2000000):
    A=(-pow(2,-(n-i),P))%P
    if 0<A<3**(i+2) and A%2==0:
        assert (1+pow(2,n+1-i,P)*(A//2))%P==0
        assert 3*8*16<3**l
        assert 2*(A//2)-A==0
        # The quotient by 7*3**(i+2) gives the centered t_i(1);
        # multiples of 3**l give centered successive t's by division.
        print('paired congruence',n,n+1,A,A//2)
        break
else: raise AssertionError
