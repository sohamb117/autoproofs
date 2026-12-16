"""Exact checks of (2) and floating diagnostics of the infinite product split."""
from fractions import Fraction as F
from math import cos, pi, log, log1p
from random import Random

def verify(d,N):
    bits=[]
    D=d
    for i in range(N+100):
        bits.append(D%2)
        D=(3*D+1)//2
    Q=3**(N+100)
    u=0
    q=[]
    for w in reversed(bits):
        u=(Q*w+2*u)//3
        q.append(u)
    q=q[::-1]
    t=[Q-2*r for r in q]
    s=sum(1-2*w for w in bits[:N])
    assert sum(t[:N])==Q*s+2*(t[N]-t[0])
    y=[abs(q[i]-Q*bits[i]) for i in range(N)]
    T=sum(r*r for r in t[:N])
    assert T+6*sum(r*r for r in y)==N*Q**2+2*(t[N]**2-t[0]**2)
    residual=N*T-sum(t[:N])**2
    diffs=0
    for m in range(1,12):
        for i in range(N-10*m):
            v=abs(q[i]-q[i+10*m])
            diffs+=(12-m)*min(v,Q-v)**2
    assert N*diffs<=36*residual
    # Directly compare the two scaled log products, retaining N+280 digits.
    K=F(d*Q+q[0],Q)
    def cost(x):
        return -log1p((cos(2*pi*float(x%1))-1)/3)
    def total(x,n):
        z=0.
        for _ in range(n):
            z+=cost(x)
            x=x*2/3
        return z
    xi=K*F(3,2)**(N-1)/2
    tests=[(xi,K/3,864,sum(cost(F(r,2*Q)) for r in y))]
    for m in range(1,12):
        a=F(2,3)**(10*m)
        tests.append((2*(1-a)*xi,K*(1/a-1)*2/3,12-m,
            sum(cost(F(q[i]-q[i+10*m],Q)) for i in range(N-10*m))))
    error=sum(w*(total(x,N+280)-total(base,280)-target) for x,base,w,target in tests)
    assert abs(error)<1.e-8
    return error
rng=Random(7)
err=[verify(d,n) for d in (1,7,10,12345) for n in (111,118,160,211,rng.randrange(212,345))]
print('identities and product splits',len(err),'largest floating residual',max(map(abs,err)))
a=F(333,106)
b=F(355,113)
assert F(302)*F(2,3)**9>F(785,100)
assert 2-2*F(7,10)**2+F(4,3)*(1-F(7,10))-F(4,9)<1
assert 520*sum(2*F(1,5)**j/j for j in range(1,15,2))-32*(2*b*b/3)>F(29,100)
