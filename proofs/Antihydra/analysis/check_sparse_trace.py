"""Forest-side, cyclic Fourier, and odd-step average checks. Requires numpy."""
from forest_trace import forest
from math import comb
import numpy as np

# ceil(m*log2(3)-2m/3), integer arithmetic
def bits(m):
    return ((3**(3*m)).bit_length()-2*m+2)//3

def logs(n,A):
    x=np.zeros(len(A),dtype=np.int64)
    v=np.full(len(A),7,dtype=np.int64)
    for j in range(5,n):
        diff=((v-A)>>j)&1
        x+=diff<<(j-5)
        v=(v*(1+diff*(pow(33,1<<(j-5),1<<n)-1)))%(1<<n)
    assert np.array_equal(v,A)
    return x

def val(x,Q,D,u):
    y=(x*u)%Q
    y=np.minimum(y,Q-y)
    z=y/Q
    return ((np.sinc((D*y%Q)/Q)*(D*y%Q)/np.maximum(D*y,1)/np.sinc(z))**2+(y==0)).sum()

total=0
expected=0
for n in range(13,32,3):
    m=n-5
    Q=1<<m
    D=1<<bits(m)
    assert D**3<< (2*m) >=3**(3*m) > (D//2)**3<<(2*m)
    a=np.array([r for r in forest(n-4) if r%32==7],dtype=np.int64)
    assert len(a)==8*comb(m,(m-8)//3)//m
    x=logs(n,a)
    assert not (x==0).any()
    pred=np.count_nonzero(x%(Q//D))/D
    if n==19:
        assert list(a[x==1])==[231]
        assert val(x[x==1],Q,D,1)>.40528
    actual=val(x,Q,D,1)
    total+=actual
    expected+=pred
    print(n,len(x),Q,D,'u=1',actual,'odd mean',pred)
    if n<=22:
        f=np.zeros(Q);f[x]=1
        c=np.fft.fft(f)/Q
        b=np.arange(1-D,D)
        for u in (1,3,5,7,Q-1):
            assert abs(val(x,Q,D,u)-Q/D*(c[u*b%Q]*(1-abs(b)/D)).sum())<1e-10
        step=np.array([val(x,Q,D,u) for u in range(1,Q,2)])
        assert abs(step.mean()-pred)<1e-10
        for l in range(1,min(9,bits(m))+1):
            for r in range(1,1<<l,2):
                # Gather the conditional mean exactly via shorter kernels.
                d=Q//np.gcd(x,Q)
                live=d>D
                y=x[live]
                gap=d[live]//(1<<l)
                b=gap>=D
                bound=len(y[b])/D
                if any(~b):
                    K=D//gap[~b]
                    t=((r*y[~b])%Q)/(Q/gap[~b])
                    bound+=np.sum((np.sin(np.pi*K*t)/(K*np.sin(np.pi*t)))**2/gap[~b])
                assert abs(step[r//2::1<<(l-1)].mean()-bound)<1e-9
print('totals through n=31',total,expected)

# Check comparisons on a toy schedule with the same one-bit update.
layers=[]
for n in (13,16,19,22):
    Q=1<<(n-5)
    D=1<<bits(n-5)
    x=logs(n,np.array([r for r in forest(n-4) if r%32==7],dtype=np.int64))
    layers.append(np.array([val(x,Q,D,u) for u in range(1,Q,2)]))
a=1
for l in range(1,5):
    def score(r,s):
        return sum(z[r//2::1<<(s-1)].mean() for z in layers[:l])
    scores=[score(a,l+1),score(a+2**l,l+1)]
    assert abs(sum(scores)/2-score(a,l))<1e-12
    a+=int(scores[1]<scores[0])*2**l
    print('toy schedule, chosen residue',a,'mod',2**(l+1),'cost',min(scores))
from fractions import Fraction as F
assert F(1575,10000)**3>F(1,256)
assert 2**23*9**125>10**125
assert 2-F(74,1000)*336 < -22 and F(200*10,2**22)<F(5,10000)
