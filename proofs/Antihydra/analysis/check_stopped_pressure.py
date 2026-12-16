"""Verify the stopped cubic bound using integer mass counts."""
from fractions import Fraction as F
from collections import defaultdict
p=F(15878,10**6)
v=F(9,5)
q=F(1,64)
rho=((1+v+v*v*q)/2)**3/v**2
assert p*(1-p)>q and v*(1-p)>1
assert rho/(1-p)**7<F(99964,100000)
assert F(99964,100000)**2000<F(1,2)

def paths(d,n,i=0,h=0,j=0):
    if i==n:
        return 64**(n-j) if h==-1 else 0
    if h<0:return 0
    if d%2==0:return paths(d//2*3,n,i+1,h-1,j)
    a=paths((3*d+1)//2,n,i+1,h+2,j)
    if i:a+=paths((3*d-1)//2,n,i+1,h-4,j+1)
    return a

def direct(d,n):
    h=0
    for i in range(n):
        h+=3*(d%2)-1
        if h<0:return i==n-1
        d+=(d+1)//2
    return False

for n in [4,7,10,13]:
    vals={}
    for d in range(1,2**n,2):
        vals[d]=paths(d,n)
        if direct(d,n): assert vals[d]>=64**n
    for L in range(1,n):
        counts=defaultdict(int)
        for x,c in vals.items():counts[x%(1<<L)]+=c
        assert F(max(counts.values()),64**n*2**(n-L))**3<=rho**(n-L)/(1-p)**L
    print('checked all odd starts and prefix lengths',n)
print('exact comparison and exponential saving passed')
