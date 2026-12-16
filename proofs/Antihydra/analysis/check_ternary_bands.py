"""Integer subgroup checks and a small independent character expansion."""
from fractions import Fraction as F
from itertools import combinations
from math import ceil
from check_ternary_central import orbit,endpoint
import numpy as np

def parameters(N):
    j=N//2
    L=(3*N+4)//5
    return j,L,3**j,3**(N-j),N-L,F(3,2)**N

def check(N,x=8,character=False,stress=False):
    j,L,P,Q,h,X=parameters(N)
    pre,y=orbit(x,L)
    W=3**(L-j)
    k=(N-1)//3
    l=k-pre.count(0)
    if stress: l=h//2
    def H(v):
        # direct integer iteration
        for _ in range(h): v+=v//2
        return v
    A={}
    # narrow range for preliminary small character checks
    lower,upper=(7,8) if x==8 else (x-1,x)
    for z in range(-ceil(2*F(3,2)**L/W),ceil(2*F(3,2)**L/W)+1):
        v=y+W*z
        n=H(v)
        if not lower*X<n<upper*X:continue
        word,n2=orbit(v,h)
        assert n==n2
        if word[-1]!=1 or word.count(0)!=l: continue
        s=-z*pow(n,-1,P)%P
        assert s not in A
        A[s]=n
        u=1+Q*(s*pow(2,-h,P)%P)
        assert (u*n-endpoint(pre+word))%(Q*P)==0
        if z==0: assert u==1
        if s and x==8:
            for D in (1,2,5,17,64,103):
                if D*2*F(3,2)**L/W > X: continue
                assert 48*X*min(D*s%(P//3),-D*s%(P//3))>=P
    actual,final=orbit(x,N)
    assert (0 in A)==(actual[L:].count(0)==l and actual[-1]==1 and lower*X<final<upper*X)
    U=1
    while U<=2*F(3,2)**L/W: U*=3
    assert all(s==0 or s%U for s in A)
    if character:
        q=P*Q
        def masks():
            if l>=0:
                for I in combinations(range(L,N-1),l):
                    yield pre+[int(i not in I) for i in range(L,N)]
        b=np.zeros(q)
        for word in masks(): b[endpoint(word)]=1
        vals=np.zeros(q)
        vals[int(lower*X)+1:ceil(upper*X)]=1
        order=2*q//3
        g=np.empty(order,dtype=np.int64)
        r=1
        for i in range(order):
            g[i]=r
            r=r*2%q
        idx=int(np.where(g==1+Q*pow(2,-h,P))[0][0])//(order//P)
        cls=np.arange(order)*idx%P
        prod=np.fft.fft(b[g])*np.fft.ifft(vals[g])*P
        traces=np.bincount(cls,weights=prod.real)+1j*np.bincount(cls,weights=prod.imag)
        target=np.zeros(P)
        for s in A:target[s]=1
        assert max(abs(traces-np.fft.fft(target)))<1e-8
        if U<P:
            for c in range(1,P//U,3):
                assert abs(traces[c::P//U].mean()-target[0])<1e-8
    return len(A),0 in A

if __name__=='__main__':
    b=F(1585,1000)
    assert 2**1584<3**1000<2**1585
    assert b-1-F(3,5)<-F('.014')
    assert 2*(b-F(2,3))*F(2,5)-F('.792')<-F('.057')
    assert (b-F(2,3))*F(2,5)-F('.792')<-F('.424')
    for N in (1000,1003,2026,10000):
        j,L,P,Q,h,X=parameters(N)
        Z=2*F(3,2)**L/3**(L-j)
        assert 16*Z*X<P and 2*N*ceil(96*X)<P
        assert X*48<P and 6*Z<P
    for x in (8,14,30,36): print('FFT',x,10,check(10,x,True))
    for x in (8,14,24):print('FFT',x,13,check(13,x,True))
    print([(n,*check(n)) for n in range(16,80,3)])
    print('stress',[(n,*check(n,stress=True)) for n in (19,34,49,64,79)])
