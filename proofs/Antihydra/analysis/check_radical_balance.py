"""Finite checks of the cubic radical comparison. Run with Python and SymPy."""
from sympy import factorint,isprime
from math import prod
from itertools import product

def roots(w,offsets):
    D=0
    R=[]
    for i in range(len(w)+1):
        for r in offsets:
            R.append((D+2**i*r)*3**(len(w)-i))
        if i<len(w):D=3*D+2**i*w[i]
    return set(R)

plus=(4,6,9)
minus=(-3,-5,-8)
count=0
for h in range(1,15):
    for w in product((0,1),repeat=h):
        A=roots(w,plus);B=roots(w,minus)
        assert len(A)==3+h+2*sum(w)
        assert len(B)==3+3*h-2*sum(w)
        assert not (A&B)
        count+=1
print('formal words through 14:',count,flush=True)

def tables(seed,N):
    d=[seed]
    for i in range(N):d.append((3*d[-1]+1)//2)
    P=[]
    for x in d:
        pair=[]
        for rr in (plus,minus):
            factors=set()
            for r in rr:
                f=factorint(abs(x+r))
                assert prod(int(p)**e for p,e in f.items())==abs(x+r)
                assert all(p<2**64 and isprime(p) for p in f)
                factors.update(int(p) for p in f if p>3)
            pair.append(factors)
        P.append(pair)
    return d,P

def test(seed,N):
    d,P=tables(seed,N)
    for h in (1,4,10,20,40):
        if h>N:continue
        bad=[]
        for t in range(N-h+1):
            a,b=[prod(set().union(*(P[i][k] for i in range(t,t+h+1)))) for k in range(2)]
            e=sum(x&1 for x in d[t:t+h])
            # nearest integer to (log_d(a/b)+2h)/4
            if not b*d[t]**(4*e)<=a*d[t]**(2*h+2)<b*d[t]**(4*e+4):
                bad.append(t)
            # elementary strict lower certificate for h=3k+1, or general floor h/3
            if a>(8*d[t]*3**h)**(3+h+2*(h//3)):
                assert 3*e>h
        print(seed,h,len(bad),max(bad,default=-1),flush=True)
    if seed==21:
        assert sum(x&1 for x in d[:4])==1
        a,b=[prod(set().union(*(P[i][k] for i in range(5)))) for k in range(2)]
        print('21 four-step ratio',a,b,flush=True)
test(7,104)
test(21,60)
