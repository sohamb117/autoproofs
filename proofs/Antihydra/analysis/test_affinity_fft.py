"""Numerical checks of the half split, suffix energy and partial grouping."""
from forest_trace import character_table_transform as ft
import numpy as np
def f(q,k):
    d=np.arange(q)
    W=np.ones(q)
    for i in range(k-1):
        W*=np.where(d%2,2/3,4/3)
        d=(3*d+1)//2
    return np.sqrt(W)*(1-2*(d%2))

for k in range(6,11):
    m=1<<k
    q=m*m
    p=np.array([pow(5,i,q) for i in range(q//4)])
    units=np.stack([p,q-p])
    wave=f(q,2*k)
    kernel=np.zeros(q)
    for i in (3,5,7,9,11,13,17,19):
        kernel[i]=1 if i==7 else i
        kernel[pow(i,-1,q)]=-kernel[i]
    a=ft((wave*(np.arange(q)%32==7))[units],False)/(q//2)*ft(kernel[units],True)
    suffix=np.fft.ifft(f(m,k))
    r=np.arange(m)
    rho=(r%2).astype(float)
    for i in range(2,k+1):
        rho*=(1+2*np.sqrt(2)/3*np.cos(2*np.pi*((r*pow(3,i-k-1,1<<i))%(1<<i))/(1<<i)))/2
    assert np.max(abs(rho-abs(suffix)**2))<1e-12
    # 5^(m/4)=1+B*m mod m^2. Characters use exponents mod m.
    B=(pow(5,m//4,q)-1)//m
    for t in range(5,k+1):
        u=np.arange(7,m,1<<t)
        c=ft((wave*(np.arange(q)%(1<<t)==7))[units],False)/(q//2)
        width=1<<(2*k-t)
        sums=a.reshape(2,-1,width).sum(axis=(0,1))
        assert max(abs(abs(sums)-abs(c[0,:width])*(1<<(t-1))))<1e-11
        total=(abs(sums.reshape(-1,m)).sum(axis=0)**2).sum()
        assert abs(total-(abs(c).reshape(2,-1,m).sum(axis=(0,1))**2).sum())<1e-9
        inv=np.array([pow(int(3**k*x*B),-1,m) for x in u])
        W=f(m,k)**2
        d=np.arange(m)
        for i in range(k-1):d=(3*d+1)//2
        W*=np.where(d%2,2/3,4/3)
        for b in range(1,m,2):
            cap=2/m*np.sqrt(W[u]*rho[(b*inv)%m]).sum()
            assert np.max(abs(c[:,b::m]))<cap+1e-12
    print('k',k,'all tests passed')
