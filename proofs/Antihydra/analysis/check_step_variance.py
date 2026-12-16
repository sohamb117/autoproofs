"""Check the two group structures in the sparse progression estimate. Requires numpy."""
from math import comb
import numpy as np
from forest_trace import forest,character_table_transform as ft

def index(n,d):
    # Discrete log to base 33 of d/7 modulo 2^n.
    x=0
    for t in range(n-5):
        if (7*pow(33,x,1<<(6+t))-d)%(1<<(6+t)):
            x+=1<<t
    assert (7*pow(33,x,1<<n)-d)%(1<<n)==0
    return x

for j in range(3,17):
    s=(j+1)//2
    r=j-s
    b=(pow(33,1<<s,1<<(5+j))-1)>>(5+s)
    mult=set()
    for x in range(1,1<<s,2):
        d=7*pow(33,x,1<<(5+j))%(1<<(5+j))
        c=pow(b*d*x,-1,1<<r)
        mult.add(c)
        for v in range(1<<r):
            z=(d+(v<<(5+s)))%(1<<(j+5))
            assert index(j+5,z)==x*(1+(c*v<<s))%(1<<j)
    assert len(mult)==1<<(r-1)
print('linearization and distinct-row counts passed to j=16')

for n in range(13,23,3):
    m=n-5
    Q=1<<m
    x=np.array([index(n,d) for d in forest(n-4) if d%32==7])
    x=x[x%2==1]
    assert len(x)==7*comb(m-1,(m-8)//3)//(m-1)
    p=np.array([pow(5,i,Q) for i in range(Q//4)])
    units=np.stack([p,Q-p])
    mu=np.zeros(Q)
    mu[x]=1/len(x)
    M=ft(mu[units],False)
    for a in sorted({m//4,m//3,m//2}):
        L=1<<a
        I=np.arange(1,L,2)
        nu=np.zeros(Q)
        nu[I]=1/len(I)
        U=ft(nu[units],False)
        moment=abs(M*U)**2
        var=moment.sum()-1
        y=np.concatenate([(i*np.array([pow(int(z),-1,Q) for z in x]))%Q for i in I])
        counts=np.bincount(y,minlength=Q)[1::2]
        normalized=counts*(Q//2)/(len(I)*len(x))
        assert abs(normalized.var()-var)<1e-9
        for j in range(2,m+1):
            q=1<<j
            products=np.outer(I,I).ravel()%q
            collision=np.bincount(products,minlength=q)@np.bincount(products,minlength=q)
            assert abs((q//2)*collision/len(I)**4-(abs(U[:,::Q//q])**4).sum())<1e-9
        if a==m//3:
            print('n',n,'odd hits',len(x),'L',L,'mean',counts.mean(),'relative variance',var,'fraction missing',(counts==0).mean())
from fractions import Fraction as F
assert 3**3000>2**4754 and 3**3000<2**4757
# H>.918, H<.919, alpha>.209
for m in range(8,2000,3):
    k=(m-8)//3
    count=7*comb(m-1,k)//(m-1)
    assert (32*m*m*count)**3*2**(2*m)>=3**(3*m)
m=10**6
assert m+1<2**20
assert F(8,100)*m+512*20 < F(91,1000)*m
assert F(168,1000)*(F(2,5)*m-1)-F(91,2000)*m-2-10-4*20>F(2,100)*m
assert F(68,1000)*m-1-6-40-3>F(67,1000)*m
print('finite constants passed')
assert 2**19*10**125>11**125
assert 2-F(72,1000)*528 < -36 and F(2200,2**36)<F(1,10**6)
assert F(3,256)+F(1,10**6)<F(12,1000)
assert F(9,1024)<F(1,100)
print('shorter progression constants passed')
