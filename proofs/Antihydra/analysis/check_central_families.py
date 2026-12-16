"""Finite checks of the ternary character projections and asymptotic margins."""
from fractions import Fraction as F
from itertools import combinations
from math import sqrt, log2
from check_ternary_central import orbit,endpoint
import numpy as np

def masks(x,N,j,r):
    fixed,_=orbit(x,j+r)
    count=(N-1)//3-fixed.count(0)
    if count<0:return
    for I in combinations(range(j+r,N-1),count):
        yield fixed+[int(i not in I) for i in range(j+r,N)]

def spectrum(N):
    q=3**N
    order=2*q//3
    units=np.empty(order,dtype=np.int64)
    a=1
    for i in range(order):
        units[i]=a
        a=a*2%q
    # Hurwitz zeta via Euler-Maclaurin, as in check_ternary_central.py.
    h=units.astype(float)/q
    Z=sum((h+i)**(-.5) for i in range(20))
    v=h+20
    Z+=-2*np.sqrt(v)+.5*v**(-.5)+v**(-1.5)/24-v**(-3.5)/384+v**(-5.5)/1024
    L=np.fft.ifft(Z)*order/sqrt(q)
    L[0]=0
    return units,L

def check(x,N,j,r,S):
    q=3**N
    Q=3**(N-j)
    P=3**j
    X=F(3,2)**N
    step=P*(X//P)
    m=N-j
    _,v0=orbit(x,j)
    assert F(3,2)**m*(2**r-v0)>step
    units,L=S
    order=len(units)
    g=int(np.where(units==1+Q)[0][0])//(order//P)
    idx=np.arange(order)*g%P
    A=np.zeros(q)
    direct=np.zeros(P)
    orig=orbit(x,N)[0]
    seen=set()
    for w in masks(x,N,j,r):
        R=endpoint(w)
        assert R%Q not in seen
        seen.add(R%Q)
        A[R]+=1
        A[(R+step)%q]-=1
        assert R%Q+step<Q
        for a in range(P):
            n=R%Q+a*Q
            v=n
            for b in reversed(w[j:]):
                assert (2*v+b)%3==0
                v=(2*v+b)//3
            assert v%2**r==v0
            if v==v0: assert R==n and orig==w
            t=(n-R)//Q*pow(R,-1,P)%P
            # Sum the infinite tail by subtracting two Hurwitz values.
            def hz(u):
                y=u+20
                return sum((u+i)**(-.5) for i in range(20))-2*sqrt(y)+.5*y**(-.5)+y**(-1.5)/24-y**(-3.5)/384+y**(-5.5)/1024
            direct[t]+=sqrt(float(X)/q)*(hz(n/q)-hz((n+step)/q))
    coeff=np.fft.fft(A[units])
    vals=coeff*L*sqrt(float(X))/(order//P)
    blocks=np.bincount(idx,weights=vals.real)+1j*np.bincount(idx,weights=vals.imag)
    assert max(abs(blocks-P*np.fft.ifft(direct)))<1e-9
    hit=orig[-1]==1 and orig.count(0)==(N-1)//3
    n=orbit(x,N)[1]
    main=sqrt(float(X))*(n**-.5-(n+step)**-.5)*hit
    assert max(abs(blocks-main))<=1.5*(float(F(3,2)**j)/2**r)**1.5
    print('x, N, hits, families, peak, max error:',x,N,hit,P,max(direct),max(abs(blocks-main)))
    return bool(hit)

if __name__=='__main__':
    assert 3**1000<2**1585 and 3**1000>2**1584
    assert F('.22')-F('.36')*F('.585')>=F('.0094')
    assert F('.584')-F('.36')*F('1.585')>F('.013')
    assert F('.585')+F('.42')*(F('1.585')-F(2,3))-F('.64')*F('1.584')<-F('.043')
    assert 1.5*2**(-.0141*1000)<.0001
    S=spectrum(10)
    for x in (8,14,30,36):
        check(x,10,2,7,S)
    S=spectrum(13)
    for x in (8,14,24):
        check(x,13,3,7,S)

def full_size_lifts(N):
    j,r=36*N//100,(22*N+99)//100
    m=N-j
    Q,P=3**m,3**j
    X=F(3,2)**N
    step=P*(X//P)
    base,v0=orbit(8,j)
    total=F(0)
    for z in (-2,-1,0,1,2,3,17,99):
        w,n=orbit(v0+2**r*z,m)
        assert w[:r]==orbit(v0,r)[0]
        assert n>0 if z>=0 else n < -step
        R=endpoint(base+w)
        assert (n-R)%Q==0
        if z==0: assert (n-R)%(P*Q)==0
        if w[-1]:
            t=(n-R)//Q*pow(R,-1,P)%P
            assert (R*(1+Q*t)-n)%(P*Q)==0
            assert ((R+step)*(1+Q*t)-n-step)%(P*Q)==0
            if z>0:
                assert F(X**3,4*n**3)<=F(2**(3*j),2**(3*r)*4*z**3)*F(3,4)**(3*j)
    assert step>=F(99,100)*X
    print('exact lifts passed',N)

if __name__=='__main__':
    for N in (1000,1003,2026):
        full_size_lifts(N)
