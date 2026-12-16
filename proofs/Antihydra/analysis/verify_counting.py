"""Check the local arithmetic in counting.md for concrete grouped vectors."""
from fractions import Fraction as Q
from random import Random

rng = Random(8)
def norm(x,p):
    if p==0: return Q(abs(x))
    if not x: return Q(0)
    num,den = x.numerator,x.denominator
    k=0
    while num%p==0: num//=p; k-=1
    while den%p==0: den//=p; k+=1
    return Q(p)**k

def verify(t, offsets, groups, d, target):
    reps = [min(g) for g in groups]
    powers = [Q(2,3)**r for r in reps]
    coeff = [sum(Q(2,3)**(r-min(g)) for r in g)/3 for g in groups]
    value = d+sum(c*x for c,x in zip(coeff,powers))
    assert value == Q(2,3)**t*target
    H=prod=Q(1)
    for prime in (0,2,3):
        local = max(norm(x,prime) for x in [d]+powers)
        H*=local
        for x in [value if prime==2 else d]+powers:
            ratio=norm(x,prime)/local
            assert 0<ratio<=1
            prod*=ratio
    assert d<=H<=d*3**t
    assert prod*H**(len(groups)+1)<=Q(d,2**t)
    assert (Q(d,2**t)**10)*H<=1
    U=max(max(g)-min(g) for g in groups)
    assert all((c*3**(U+1)).denominator==1 for c in coeff)
    assert sorted(sum(groups,[]))==offsets

x=[8]
for _ in range(1024): x.append(3*x[-1]//2)
checks=0
for t in (32,64,128,256,512):
    offsets=[i for i in range(t) if x[t+i]%2==0]
    groups=[[r] for r in offsets]
    while groups:
        verify(t,offsets,groups,x[t]-1,x[2*t]-1)
        checks+=1
        if len(groups)==1: break
        i,j=sorted(rng.sample(range(len(groups)),2))
        groups[i]+=groups.pop(j)
print(checks,'grouped vectors passed exact arithmetic checks')
