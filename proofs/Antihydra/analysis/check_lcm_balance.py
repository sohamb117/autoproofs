"""Exact powers, gcds and integer comparisons for the lcm test."""
from math import lcm,comb
from fractions import Fraction as F
plus=(4,6,9)
minus=(-3,-5,-8)
def poly(h):
    H=h+1
    return F(29,10)*(h+8)**3-(3*H+F(425,100)*comb(3*H,2)+F(2378,1000)*h*(h+1)*(h+2)+3*H**2+F(1585,1000)*h)
v=[poly(i) for i in range(4)]
while v:
    assert v[0]>0
    v=[b-a for a,b in zip(v,v[1:])]
def block(d,h):
    x=d
    e=0
    m=n=1
    for i in range(h+1):
        m=lcm(m,*(x+r for r in plus))
        n=lcm(n,*(x+r for r in minus))
        if i<h:
            e+=x&1
            x+=(x>>1)+(x&1)
    # equivalent to |log_d(m/n) - (4e-2h)| < 1
    z=4*e-2*h
    a,b=m*d**max(-z,0),n*d**max(z,0)
    return a*d>b and b*d>a, e, m, n
for seed in (7,21):
    x=seed
    bad=[[] for _ in range(13)]
    for t in range(201):
        for h in range(1,13):
            if not block(x,h)[0]:bad[h].append(t)
        x+=(x>>1)+(x&1)
    print(seed,'last misses of stronger margin', [max(z,default=-1) for z in bad[1:]])
for h in (1,2,4,6,8,10):
    t=5*(h+8)**3
    x=7
    for _ in range(t):
        x+=(x>>1)+(x&1)
    ok,e,m,n=block(x,h)
    assert ok
    print('t,h,odd count, lcm bits:',t,h,e,m.bit_length(),n.bit_length())
ok,e,m,n=block(21,4)
print('21 start',ok,e,m,n)
