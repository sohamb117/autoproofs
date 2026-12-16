"""Integer certificate for the 160-step affinity contraction. Standard library."""
from fractions import Fraction as F
from math import isqrt
N=8192
S=10**10
def ceilroot(x):
    return isqrt(x)+1

def cell(i):
    # Approximate cos at the midpoint folded to [0,pi]. Error < 1e-6.
    t=F(min(2*i+1,2*N-2*i-1),N)*F(355,113)
    term=c=F(1)
    for j in range(1,11):
        term*=-t*t/((2*j-1)*(2*j))
        c+=term
    # sqrt(2) approximated to within 1e-9.
    p=F(1,2)+F(1414213562,3000000000)*c
    err=F(8,5*N)+F(1,10**6)
    return tuple(ceilroot(int(S*S*q*r/3)) for q in (p+err,1-p+err) for r in (1,2))

def atan_bounds(n):
    a=sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(12))
    return a,a+F(1,25*n**25)

def certificate():
    a,b=atan_bounds(5)
    c,d=atan_bounds(239)
    assert F(355,113)-F(3,10**7)<16*a-4*d<16*b-4*c<F(355,113)
    assert 1414213562**2<2*10**18<1414213563**2
    from math import factorial
    assert F(22,7)**21/factorial(21)<F(1,10**8)
    weights=[cell(i) for i in range(N)]
    v=[S]*N
    for step in range(160):
        u=[]
        for i,(a,b,c,d) in enumerate(weights):
            j=3*i//2
            x=max(v[j%N],v[(j+1)%N])
            y=max(v[(j+N//2)%N],v[(j+1+N//2)%N])
            u.append((max(a*x+d*y,b*x+c*y)+S-1)//S)
        v=u
        if step==39: assert 1000*max(v)<295*S
    print('upper bound after 160 steps',max(v),'/',S)
    assert 2**15*max(v)**2<S**2
    assert 3**200<2**317 and 32**500<27**500*2**123
    slope=F(15,160)*F(149,150)-F(317,200*150)-F(41,500)
    assert 30000*slope>16
    print('partial grouping through floor(k/150) certified from k=30000')
    # b>=39 implies k<=40*b+44. Compare cubes, without logs.
    ratio=F(200,59)**6/F(32,27)**40
    assert ratio>1
    assert F(4,243)**3*ratio**39>F(32,27)**44
    print('absolute second moment exceeds G^k for k>=1565')
if __name__=='__main__':certificate()
