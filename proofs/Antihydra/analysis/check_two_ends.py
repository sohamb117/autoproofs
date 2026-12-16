"""Check two_ends.md margins and scaled determinant chains by exact enumeration."""
from math import log, log2
from fractions import Fraction
assert .01584+3/10**8 < .009998*log2(3)
assert 1.000001*log2(3)+3/10**8 < 1.5851
assert (1.5851+2**-19)/(1.5851+.01584)+1.586/2**22 < .99012
assert 3200*log2(1.01)>44
s=log(1/.45)
assert s*.00985/log(1.01)>.78
assert s/log(2.72)>.54
assert s*(1/log(2.72)+.00985/log(1.01))>1.588
assert .89*(.631-1/1.588)>.001
def witness(N,r,t,U):
    T={}
    for u in range(-U,U+1):
        def term(i):
            q=2**(N-i)
            return (-u*pow(7*3**(i+1),-1,q)+q//2)%q-q//2
        v=[term(i) for i in range(r,t+1)]
        key=tuple((a-3*b)//2**(N-i-1) for i,(a,b) in enumerate(zip(v,v[1:]),r))
        if key in T:
            w,y=T[key]
            assert v[0]-y[0]==3**(t-r)*(v[-1]-y[-1])
            b=w-u
            A,rem=divmod(7*3**(t+1)*(v[-1]-y[-1])-b,2**(N-r))
            assert not rem and 0<abs(A)<=8*3**(r+1)
            return Fraction(2**N*A,b)
        T[key]=u,v
# Larger test frequency windows make genuine collisions more likely.
# Synthetic chains additionally exercise equality across many successive gaps.
hits=0
for r,t,U in [(3,6,20),(5,9,32),(7,10,18)]:
    for n in range(t+12,t+100):
        hits+=witness(n,r,t,U) is not None
assert hits>0
print('actual colliding horizons across test blocks',hits)
for r in (20,60,100):
    t=r+9
    M=3**(t+1)
    n=3**t
    # Only the congruence conditions are imposed for this chain.
    # Use modular powers as n is exponentially large.
    seq=[]
    for j in range(0,r+1,2):
        a=7*2**(r-j)
        b=7
        assert (b+pow(2,n+j-r,M)*a)%M==0 and a<=8*3**(r+1)
        assert (2**2+1)*8*3**(r+1)*b<M
        seq.append(Fraction(2**j*a,b))
    assert len(set(seq))==1
print('scaled chains and exponent margins passed')
