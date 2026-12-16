"""Checks for low_zeros.md. Does not compute L-function zeros."""
from fractions import Fraction as F
from math import comb,cos,sin,sqrt,sinh,pi,tau
from cmath import exp
from check_harmonic import orbit

def log_bound(x):
    t=(x-1)/(x+1)
    y=sum(2*t**k/k for k in range(1,161,2))
    return y,y+2*t**161/(161*(1- t*t))
a,b=log_bound(F(2))
c,d=log_bound(F(3))
assert a>F('.693') and b<F('.694')
assert (1+F(1, 1000000))*(d-2*a/3)/2<F('.319')
assert F(10,36)<F('.5271')**2
assert min((F('.3465')-F('.319'))/2,F('.693')-F('.319')+F(1,6)-F('.5271'),
           F(1,6)-F('.319')/2)>F('.0071')
assert 31*log_bound(F(10))[1]*6<F('.0011')*1000000 and 4<F('.0011')*1000000
assert log_bound(F(7))[0]>F('.7')*F('2')*F('1.33')
assert 7<F('2.66')**2 and F('.7')/(3*10)>F(1,100)
print('large-N margins passed')

def check(N,L):
    P=1<<L
    q=1<<N
    def hit(x):
        h=1
        for j in range(1,N+1):
            h+=3*(x&1)-1
            if h==0:return j
            x=(3*x+1)//2
        return None
    A={x for x in range(7,q,P) if hit(x)==N}
    neg={(x+q//2)%q for x in A}
    assert not A&neg
    def f(x):return int(x in A)-int(x in neg)
    assert f(1)==f(q-1)==0
    for S in [A|neg,{pow(x,-1,q) for x in A|neg}]:
        assert all(7*x>=P*i for i,x in enumerate(sorted(S-{7}),1))
    h=1; x=7
    for _ in range(L):
        h+=3*(x%2)-1
        x=(3*x+1)//2
        assert h>0
    m=N-L
    assert len(A)==(h*comb(m,(m-h)//3)//m if m>=h else 0)
    if N<=16 and A:
        M=q//4
        idx={pow(5,i,q):i for i in range(M)}
        def pair(x):
            if x in idx:return (1,idx[x])
            return -1,idx[-x%q]
        coeffs=[]
        for k in range(1,M,2):
            for sign in (1,-1):
                val=sum((sign if pair(x)[0]<0 else 1)*exp(-1j*tau*((k*pair(x)[1])%M)/M) for x in A)/M
                coeffs.append((k,sign,val))
        for y in A|neg|{1,7,23,q-1}:
            s,i=pair(y)
            for t in (1,-1):
                ans=sum(v*(sig if s<0 else 1)*exp(1j*tau*((t*k*i)%M)/M)
                        for k,sig,v in coeffs)
                assert abs(ans-f(pow(y,t,q)))<1e-8
    print('forest',N,L,len(A),f(7))
for N in range(10,38,3):check(N,N//2)
for N in (10,13,16):check(N,4)

def I0(z):
    w=s=1
    for i in range(1,50):
        w*=z*z/(4*i*i)
        s+=w
    return s
for R in [3,20,60]:
    n=5000
    vals=[I0(sqrt(R*R-(i*R/n)**2)/6) for i in range(n+1)]
    for t in [0,.07,1/6, .2, .75]:
        observed=sum((1 if i in (0,n) else 2 if i%2==0 else 4)*cos(t*i*R/n)*v for i,v in enumerate(vals))*2*R/(3*n)
        u=sqrt(abs(1/36-t*t))
        pred=2*R if u==0 else 2*(sinh(R*u) if t<1/6 else sin(R*u))/u
        assert abs(observed-pred)<1e-8*max(1,abs(pred))
print('transform quadrature passed')
h=1
for bit in orbit(7,10**6)[1]:
    h+=3*bit-1
    assert h>0
print('seed seven survived through 1000000, final height',h)
