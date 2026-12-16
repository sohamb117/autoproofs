"""Use python-flint to check the distinguished factors with exact arithmetic."""
from flint import fmpz_poly
from math import log,sqrt
def v2(x):
    x=int(x)
    return (x&-x).bit_length()-1

x=8
z=fmpz_poly([0,1])
B=fmpz_poly([-2042])
factors=set()
samples=[]
for j in range(161):
    digit=x%2
    x=3*x//2
    if j<12 or not digit:continue
    B+=z**(j-11)
    u,parts=B.factor()
    selected=[g for g,e in parts if g[0]%2==0]
    assert len(selected)==1 and str(selected[0]) not in factors
    g=selected[0]
    factors.add(str(g))
    d=g.degree()
    val=sum(int(g[i])*2**i*3**(d-i) for i in range(d+1))
    assert v2(val)==j-10+v2(x)
    assert abs(val)<=5**d*(2042+j)
    samples.append((j,d))
print('prefixes',len(samples),'proper factors',[(j,d) for j,d in samples if d<j-11])
n=10**6
l=log(n)
err=1500*l*l/n**2+40*l/n**5+8*l/n
print('error bound',err)
assert err<.01
