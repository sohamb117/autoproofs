"""Run with NumPy. The zero search is numerical and not a completeness proof."""
import numpy as np
from fractions import Fraction as F
from math import comb,factorial,log,sqrt,pi
from forest_trace import forest,first,character_table_transform,lambda_base,logs

def exp_lower(x):
    return sum(F(x)**k/factorial(k) for k in range(201))
assert logs(23)[0]-logs(7)[1]>F('1.18')
assert 24*F('1.18')**2>33 and 48*F('1.18')>56
assert 8*(1+F(23,55))*10**13<exp_lower(33)
assert 16*10002*10**20<exp_lower(64)
assert F(3)*F(101,100)<exp_lower(2)
assert sum((-1)**i*F(3,2)**(2*i)/factorial(2*i) for i in range(6))>F('.07')
assert logs(2)[1]<F('.7')
assert 2*1152*13*10**60<exp_lower(13*F('13.65'))
print('rational margins passed')

for N in (13,16,19):
    q=1<<N
    A={r for r in forest(N-4) if r%32==7}
    assert A=={r for r in range(7,q,32) if first(r,N)==N}
    k=(N-13)//3
    assert len(A)*(N-5)==8*comb(N-5,k)
    r=np.fromiter((pow(5,i,q) for i in range(q//4)),dtype=np.int64)
    r=np.stack([r,q-r])
    f=np.zeros(q); f[list(A)]=1
    c=character_table_transform(f[r],False)/(q//2)
    inv=pow(-1,1,q//4)*np.arange(q//4)%(q//4)
    diff=c-c[:,inv]
    assert np.max(abs(diff[:,[0,q//8]]))<1e-14
    assert np.max(abs(character_table_transform(diff,True)-(f[r]-f[r[:,inv]])))<1e-12
    print('level',N,'forests',len(A))

# A primitive even character modulo 32 with chi(5)=exp(2 pi i/8).
q=32
chi=np.zeros(q,complex)
for k in range(8):
    r=pow(5,k,q)
    chi[r]=chi[q-r]=np.exp(2j*pi*k/8)
assert abs(chi[7].imag)>.99
eps=sum(chi*np.exp(2j*pi*np.arange(q)/q))/sqrt(q)
assert abs(abs(eps)-1)<1.e-12
terms=64
x=np.arange(1,terms*q,2,dtype=float)
weights=chi[x.astype(int)%q]/np.sqrt(x)
r=np.arange(1,q,2); y=x[-1]+1+r
def hardy(t):
    s=.5+1j*t[:,None]
    v=np.exp(-1j*t[:,None]*np.log(x))@weights
    tail=y**(-s)*(y/q/(s-1)+.5)
    coeff=s
    for i,c in enumerate([1/12,-1/720,1/30240,-1/1209600,1/47900160,-691/1307674368000]):
        tail+=y**(-s)*coeff*c*(q/y)**(2*i+1)
        coeff=coeff*(s+2*i+1)*(s+2*i+2)
    v+=tail@chi[r]
    z=s[:,0]/2
    # Shift the log gamma argument by 20 before using Stirling.
    w=z+20
    g=(w-.5)*np.log(w)-w+1/(12*w)-1/(360*w**3)+1/(1260*w**5)-1/(1680*w**7)
    for j in range(20):g-=np.log(z+j)
    v*=np.exp(1j*(g.imag+t*log(q/pi)/2-np.angle(eps)/2))
    assert np.max(abs(v.imag))<1e-9
    return v.real

def roots(step):
    T=(240+log(400*13))/3
    grid=np.linspace(-T,T,int(2*T/step)+1)
    vals=np.concatenate([hardy(a) for a in np.array_split(grid,1+len(grid)//256)])
    i=np.where(vals[:-1]*vals[1:]<0)[0]
    a,b=grid[i],grid[i+1]
    for _ in range(40):
        mid=(a+b)/2
        left=hardy(mid)*vals[i]>0
        a,b=np.where(left,mid,a),np.where(left,b,mid)
    return (a+b)/2
t=roots(.03)
t2=roots(.012)
assert len(t)==len(t2) and np.max(abs(t-t2))<1e-10
H=2j*sqrt(2*pi/48)*np.exp(-t*t/96-np.exp(-240)*np.cosh(3*t))*np.sin(log(7)*t)
Z=sum(H)
# The rational bounds in the note control the Gaussian replacement.
P=0j
for d in range(3,501,2):
    v=chi[d%q]
    P-=log(lambda_base(d))/sqrt(d)*(v-v.conjugate())*(np.exp(-24*log(d/7)**2)-np.exp(-24*log(7*d)**2))
print('sign changes',len(t),'zero sum',Z,'prime sum',P,'error',abs(Z-P))
assert abs(Z-P)<1e-9
