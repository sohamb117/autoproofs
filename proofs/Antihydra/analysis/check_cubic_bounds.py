"""Compile and validate finite upper bounds on U_3 at the actual input."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
from subprocess import run,check_output
from tempfile import TemporaryDirectory
with TemporaryDirectory() as temp:
    exe=Path(temp)/'verify'
    run(['c++','-O3','-std=c++17',str(Path(__file__).with_name('check_cubic_paths.cpp')),'-o',exe],check=True)
    rows=[list(map(int,l.split())) for l in check_output([exe]).splitlines()]
assert len(rows)==101 and 8*3**194<2**(126+194)
def direct(x,n,s=0,j=0):
    if n==0:
        yield s,j
        return
    yield from direct((3*x+1)//2,n-1,s+(x%2),j)
    if x%2:yield from direct((3*x)//2,n-1,s-1,j+1)
best=F(0)
for k,(n,*a) in enumerate(rows):
    assert n==3*k+1 and len(a)==5 and not a[0]
    if n<=31:
        b=[0]*5
        for z,j in direct(11,n-1,1):
            if j<=4 and z<=k:b[j]+=1
        assert a==b
    lo=sum(F(c,64**j) for j,c in enumerate(a))
    tail=sum(F(comb(min(n,k+2*j),j),64**j) for j in range(5,n+1))
    hi=lo+tail
    assert hi<F('.162')
    best=max(best,hi)
    if n in (19,82,151,202,301):print(n,a,float(lo),float(hi))
print('worst upper bound',float(best))
