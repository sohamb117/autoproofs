"""Integer checks for ternary endpoint lifts and a separate central-value FFT."""
from fractions import Fraction as Q
from math import sqrt
from itertools import combinations

R=7
P=2**R

def orbit(x,n):
    out=[]
    for _ in range(n):
        out.append(x%2)
        x+=x//2
    return out,x

def words(x,n):
    fixed=orbit(x,R+1)[0]
    k=(n-1)//3
    j=k-fixed.count(0)
    if not 0<=j<=n-R-2:return
    for I in combinations(range(R+1,n-1),j):
        yield fixed+[int(i not in I) for i in range(R+1,n)]

def endpoint(w):
    n=len(w)
    return -sum(v*2**i*3**(n-i-1) for i,v in enumerate(w))*pow(2**n,-1,3**n)%3**n

def check(x,n):
    q=3**n
    B=Q(3,2)**(n-1)
    step=3*(B//3)
    bits,val=orbit(x,n)
    y=x*3//2
    hit=bits.count(0)==(n-1)//3 and bits[-1]==1
    trace=0.
    count=0
    for w in words(x,n):
        count+=1
        r=endpoint(w)
        assert r%3==1 and r%(q//3)==endpoint(w[1:])
        for j in range(3):
            m=(r+j*(q//3))%q
            assert 0<m<m+step<q
            u=m
            for v in reversed(w[1:]):
                assert (2*u+v)%3==0
                u=(2*u+v)//3
            assert u%P==y and B*(u-1)<m<=B*u
            assert (u!=y or (j==0 and m==val))
            # The three lifts above repeat every q. Group whole periods.
            for l in range(16000 if n==10 else 2):
                a=m+l*q
                trace+=(2 if j==0 else -1)*sqrt(float(B))*(a**-.5-(a+step)**-.5)
    if x==8:assert (trace>.018 if hit else abs(trace)<.0021)
    return count,trace,hit

def fft(x,n=10):
    import numpy as np
    q=3**n
    order=2*q//3
    idx=np.empty(order,dtype=np.int64)
    r=1
    for i in range(order):
        idx[i]=r
        r=r*2%q
    assert len(set(idx))==order
    # Euler-Maclaurin for zeta(1/2, a), then character transform.
    h=idx.astype(float)/q
    Z=sum((h+j)**(-.5) for j in range(20))
    v=h+20
    Z+=-2*np.sqrt(v)+.5*v**(-.5)+v**(-1.5)/24-v**(-3.5)/384+v**(-5.5)/1024
    L=np.fft.ifft(Z)*order/sqrt(q)
    B=Q(3,2)**(n-1)
    step=3*(B//3)
    A=np.zeros(q)
    for w in words(x,n):
        r=endpoint(w)
        A[r]+=1
        A[(r+step)%q]-=1
    C=np.fft.fft(A[idx])
    C[::3]=0
    trace=3*sqrt(float(B))/order*np.dot(C,L)
    baseline=check(x,n)[1]
    assert abs(trace-baseline)<1e-10,(trace,baseline)
    return trace.real

if __name__=='__main__':
    for n in (10,13,16,19,22,25):
        print('seed 8',n,check(8,n))
    for x in (8,14,30,36):
        print('FFT at',x,fft(x),check(x,10))
    for x,n in ((14,19),(16,22),(20,19),(24,13),(30,10),(36,10),(46,16)):
        assert check(x,n)[2]
