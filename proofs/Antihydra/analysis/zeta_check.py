"""Exact sign checks and numerical Mellin diagnostics. Uses mpmath."""
from fractions import Fraction as Q
from math import log,pi,sin
import cmath
from mpmath import mp

a=Q(2,3)
b=log(1.5)
def tent(t):
    x=t%2
    return min(x,2-x)

def R(x):
    assert Q(1)<=x<=9
    return sum(a**i*tent(x/a**i)-(x if i<0 else 0) for i in range(-6,130))

def verify():
    d=[7]
    for _ in range(500):d.append((3*d[-1]+1)//2)
    K=d[-1]*a**500
    assert Q(77,10)<K<8
    for n in range(1,75):
        for direction in (1,-1):
            h=direction*a**n/2
            for j in range(n):
                old=tent(K/a**j)
                new=tent((K+h)/a**j)
                assert (new-old)*a**j>=h*(1-2*(d[j]%2))
    return K
def sample(B):
    mp.dps=18
    k=verify()
    print('K',float(k))
    x=[Q(1),Q(11,10),Q(7),k]
    c0=.5+(1+log(2/pi))/b
    u=[log(float(t))/b for t in x]
    truth=[float(R(t)/t)+v for t,v in zip(x,u)]
    approx=[c0]*len(x)
    for j in range(1,B+1):
        z=2j*pi*j/b
        c=2*(2**(1-z)-1)*complex(mp.zeta(z))/(b*z*(1+z))
        for i,v in enumerate(u):approx[i]+=2*(c*cmath.exp(2j*pi*j*v)).real
        if j in (16,64,256,B):
            print(j, 'errors', [round(t-v,8) for t,v in zip(approx,truth)],flush=True)
def prime_check(Y=100000):
    import numpy as np
    top=int(np.e*Y)
    sieve=np.ones(top+1,dtype=bool)
    sieve[:2]=False
    for p in range(2,int(top**.5)+1):
        if sieve[p]:sieve[p*p::p]=False
    powers=[]
    for p in np.flatnonzero(sieve)[1:]:
        q=int(p)
        r=1
        while q<=top:
            powers.append((log(q),min(1,1+log(Y/q))/(r*q)))
            q*=int(p)
            r+=1
    xs,ws=np.array(powers).T
    for k in [1,5,20,100,512]:
        z=2j*pi*k/b
        v=complex((1-2**(z-1))*mp.zeta(1-z))
        approx=np.exp(np.sum(ws*np.exp(z*xs)))
        fact=complex(2**z*mp.pi**(z-1)*mp.sin(mp.pi*z/2)*mp.gamma(1-z))
        assert abs(4*2**(-z)*fact*v-2*(2**(1-z)-1)*complex(mp.zeta(z)))<1e-8
        print('k, odd prime relative error',k,abs(approx/v-1))
if __name__=='__main__':
    sample(512)
    prime_check()
