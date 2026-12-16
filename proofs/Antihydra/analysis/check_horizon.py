"""Sanity checks for horizon.md. No finite test establishes the asymptotic result."""
from math import log,log2,sqrt,ceil
from fractions import Fraction as F
from collections import Counter
def H(x):
    return -sum(p*log2(p) for p in x if p)
def h(x):return H([x,1-x])
b=log2(3)
a=1/b
p,q=.28621,.07883
assert a*(2-a)-h(p)>.000012 and a*a-h(q)>.000029
assert 1-b/2*(1-h(p))/.49>h(.2)
assert .499999+.2*b/2>(1+b/2)/3
assert .499999+b/2*p+(1.30-b/2)*q-2.30/3>.00015
assert q+(1-h(q))/log2((1-q)/q)<.249
assert h(.499999)<1-1e-13
v=sqrt(log(2)*3e-20/.98)
assert h(v)+v<1e-6
print('Endpoint margin',.499999+b/2*p+(1.30-b/2)*q-2.30/3,'entropy error rate',h(v)+v)
for i in range(301):
    for j in range(301-i):
        x=[i/300,j/300,(300-i-j)/300]
        assert H([(1-t)/2 for t in x])+1e-13>=1+(1-a)*H(x)

def Ds(n):
    v=[0]
    for i in range(n):v=[3*y+(bit<<i) for bit in (0,1) for y in v]
    return v
def dims(m,r):
    k=int(r/b);l=min(k,m-k)-ceil(1e-5*m)
    return k,l,3**k,2**(m+r),2**(r+l)
def check_bins(m,r):
    k,l,N,P,M=dims(m,r)
    Q=pow(3,-m,M)
    V=[(x*Q%M)*N//M for x in Ds(l)]
    return len(V)-len(set(V))
def check_grid(m,r):
    k,l,N,P,M=dims(m,r)
    mid=m-k-l
    groups={}
    for seed in range(1,2**(m+1)):
        x=seed;parts=[]
        for length in (k,mid,l):
            D=0
            for i in range(length):
                D=3*D+((x&1)<<i)
                x=3*x//2
            parts.append(D)
        z,u,v=parts
        Y=x%(2**r)
        A=-pow(P,-1,N)*z%N
        J=(pow(3,-m,M)*v%M)*N//M
        groups.setdefault((u,Y),set()).add((A+J)%N)
        assert (seed*3**m-3**(m-k)*z-2**k*3**l*u-2**(m-l)*v-2**m*Y)%P==0
    return max(map(len,groups.values()))
coll=[]; peak=0
for m in range(6,39):
    for r in [int(b*m/2),13*m//10]:
        d=check_bins(m,r)
        if d:coll.append((m,r,d))
        if m<=14:peak=max(peak,check_grid(m,r))
assert peak<=8
print('Max grid multiplicity',peak,'small-scale bin collision cases',coll)
hp=log2((1-p)/p)
assert (.499999+1/hp)/10000<.000126
assert 1-(b/2*(1-h(p))+.0001)/.49>h(.2)
assert .499999*.9999+.2*b/2>(1+b/2)/3
print('Worst-case fixed-prefix endpoint margin',.499999*.9999+(b/2)*p+(1.30-b/2)*q-2.30/3-.0001/hp)
