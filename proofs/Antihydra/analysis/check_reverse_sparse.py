"""Numerical margins and grouped recurrence identities for reverse_sparse.md."""
from fractions import Fraction as F
from random import Random
from itertools import product
from math import prod

def log_interval(x):
    assert x>1
    z=(x-1)/(x+1)
    y=sum(2*z**k/k for k in range(1,801,2))
    return y,y+2*z**801/(801*(1-z*z))
def low(x):return log_interval(F(x))[0]
def high(x):return log_interval(F(x))[1]
assert 3**1000 < 2**1585 and 3**10000>2**15849
assert 1-3*F('.5849')+F('.02')+3*F('1.585')*F('.135')<-F('.09')
assert F('.21')*(5*high(2)+1)<1
assert F('.004')*F('.21')*F('.798')/high(4)>F('.0004')
assert low(F(1000,202))*F('.627')>high('2.72')
assert (1-F(100,272)-F('.0002'))*F('1.5849')>1
print('constant margins passed')
rng=Random(735)
def val(x,p):
    assert x
    z=0
    while x%p==0:
        z+=1
        x//=p
    return z
def test(r,u,b,L,m):
    ts=[]
    for s in range(r,4*r+1):
        M=1<<s
        ts.append((-u*pow(b*3**(L+m-s+1),-1,M)+M//2)%M-M//2)
    assert val(ts[0],2)==val(u,2)<r
    words={}
    for j,(x,y) in enumerate(zip(ts,ts[1:])):
        c,z=divmod(y-3*x,1<<(r+j))
        assert not z and abs(c)<=2
        if c:words[j]=c
    # Group by eight bins to test the subsum and global identity, including
    # nonsparse codes for which the sparse height estimate need not apply.
    nums={}
    for j,c in words.items():
        i=8*j//(3*r)
        nums[i]=nums.get(i,0)+c*2**(r+j)*3**(3*r-j)
    init=3**(3*r+1)*ts[0]
    assert init+sum(nums.values())==3*ts[-1]
    assert all(val(v,2)>=r for v in nums.values())
    assert len(set(val(v,3) for v in nums.values()))==len(nums)>0
    for a in nums.values(): assert a%2**r==0
count=0
for r in range(2,12):
    for u in range(1,2**r):
        test(r,u,7,4,4*r+10)
        count+=1
for _ in range(300):
    r=rng.randrange(12,110)
    test(r,rng.randrange(1,1<<r),rng.choice([7,-37,1]),rng.randrange(50),5*r)
    count+=1
print('grouped codes checked',count)
