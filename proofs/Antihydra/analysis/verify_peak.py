"""Check a counterexample to symmetric.md (1). No floating-point arithmetic."""
from math import factorial
from pathlib import Path
K=int(Path(__file__).with_name('peak.hex').read_text(),16)
assert K>0
B=1<<13
U=1<<48
def ceildiv(n,d):
    return -(-n//d)
def upper(j):
    # x in [0,j/B] capped at 1/2. Cosine lower polynomial at the right endpoint.
    # 2*pi*j/B <= 2*(355/113)*j/B. Taylor P14 decreases up to pi:
    # its negative derivative S13 >= sin on [0,pi]. For j=B/2 use -1.
    if j==B//2:
        z=ceildiv(2*U,3)
    else:
        p=710*j; q=113*B
        assert p*106<=333*q
        den=factorial(14)*q**14
        num=sum((-1)**r*(factorial(14)//factorial(2*r))*p**(2*r)*q**(14-2*r) for r in range(8))
        z=ceildiv(U*(den-num),3*den)
    assert 0<=z<U
    term=U
    total=0
    for r in range(1,25):
        term=ceildiv(term*z,U)
        total+=ceildiv(term,r)
    # Bound sum_{r>=25} z^r/r by z^25/(25*(1-z)), scaled by U.
    return total+ceildiv(term*z,25*(U-z))
tab=[upper(j) for j in range(B//2+1)]
n=5100
p=K;q=1
rs=[]
for j in range(n+110):
    r=p%q
    rs.append((q,r))
    if j==n:assert 100*p<q
    p*=2;q*=3
base=lag=illegal=0
for j in range(n):
    den,r=rs[j]
    v=min(r,den-r)
    illegal+=3*v>den
    base+=864*tab[ceildiv(B*v,den)]
    for m in range(1,12):
        q,s=rs[j+10*m]
        u=(2*(r*3**(10*m)-s))%q
        lag+=(12-m)*tab[ceildiv(B*min(u,q-u),q)]
# tail argument at most 2/100; 930*7*(2/100)^2*9/5 <5
assert 930*7*4*9<5*10000*5
upper_cost=ceildiv(base+lag,U)+5
h=K.bit_length()-1
# ln(2) > 693147/10^6, from first 7 terms of 2 atanh(1/3)
from fractions import Fraction as F
assert sum(2*F(1,3)**j/j for j in range(1,14,2))>F(693147,10**6)
lower_log=1040*h*693147//10**6-2*upper_cost-2-11
print('bits',h+1,'upper costs',ceildiv(base,U),ceildiv(lag,U),'total with tail',upper_cost)
print('lower bound on log integral',lower_log,'strictly forbidden phases',illegal)
assert lower_log>200000
