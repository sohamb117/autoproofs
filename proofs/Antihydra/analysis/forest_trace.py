"""Exact first-hit forests and a numerical completed-L identity check. Requires numpy."""
from math import comb, log, isqrt
from fractions import Fraction as F
import numpy as np

def forest(t):
    # Parity bit zero consumes a pending node, one creates three children.
    # Keep d_0 = offset + slope*d_i modulo 2^N using d_i=(2*d_{i+1}-bit)/3.
    N = t+4
    q = 1<<N
    a = pow(3,-1,q)
    def visit(m,h,offset,slope):
        if h==0:
            if m==0: yield offset
            return
        if h>m: return
        u=slope*a%q
        yield from visit(m-1,h-1,offset,2*u%q)
        yield from visit(m-1,h+2,(offset-u)%q,2*u%q)
    offset,slope=0,1
    for bit in (1,1,1,0):
        u=slope*a%q
        offset,slope=(offset-u*bit)%q,2*u%q
    yield from visit(t,6,offset,slope)

def first(d,N):
    h=1
    for j in range(1,N+1):
        h+=3*(d&1)-1
        if h==0: return j
        d+=(d+1)//2
    return None

def mass(t):
    return F(6*comb(t,(t-6)//3),t*(1<<t))

def lambda_base(n):
    for i in range(2,isqrt(n)+1):
        if n%i==0:
            while n%i==0: n//=i
            return i if n==1 else 1
    return n

# Enclose logs by the odd-power series for 2 atanh((x-1)/(x+1)).
def logs(n):
    k=n.bit_length()-1
    def bounds(z):
        low=sum(2*z**(2*j+1)/(2*j+1) for j in range(9))
        return low,low+2*z**19/(19*(1-z*z))
    l,h=bounds(F(1,3))
    u,v=bounds(F(n-(1<<k),n+(1<<k)))
    return k*l+u,k*h+v

def tail_proof():
    M=1015
    w=logs(7)[0]*F(6,343)
    terms=[logs(lambda_base(d))[1]*F(d-1,d**3) for d in range(23,M+1,16)]
    rest=(1+logs(M)[1])/(16*M)
    s=sum(terms)
    assert s/w < F(232,1000) and rest/w < F(15,1000)
    print('certified upper bounds on competing mass',float(s/w),float(rest/w))

def character_table_transform(values, positive):
    # Chi((-1)^b*5^k) = (-1)^(eb) exp(2 pi i u k/(q/4)).
    plus,minus=values
    v=np.stack((plus+minus,plus-minus))
    return np.fft.ifft(v,axis=1)*len(plus) if positive else np.fft.fft(v,axis=1)

def L_ratio(s,r,q):
    # Sum over positive integers in each odd residue class. Euler-Maclaurin
    # for the progression tail after 12 terms. Derivative in s included.
    v=np.zeros(r.shape); dv=np.zeros(r.shape)
    for i in range(12):
        x=r+i*q
        term=x**(-s)
        v+=term; dv-=term*np.log(x)
    x=r+12*q
    for k,c in [(-1,1/(s-1)),(0,.5),(1,s/12),(3,-s*(s+1)*(s+2)/720),
                (5,s*(s+1)*(s+2)*(s+3)*(s+4)/30240)]:
        term=c*(q/x)**k*x**(-s)
        v+=term
        slope=-1/(s-1) if k==-1 else sum(1/(s+i) for i in range(k))
        dv+=term*(slope-np.log(x))
    return character_table_transform(dv,True)/character_table_transform(v,True)

def check(t,cut=200000):
    N=t+4
    q=2**N
    hits=set(forest(t))
    p=mass(t)
    assert len(hits)==p*2**t
    assert hits=={d for d in range(7,q,16) if first(d,N)==N}
    r=np.fromiter((pow(5,k,q) for k in range(q//4)),dtype=np.int64)
    r=np.stack((r,q-r))
    f=np.zeros(q)
    f[list(hits)]=1
    f[[d^(q//2) for d in hits]]=-1
    assert (f==-1).sum()==(f==1).sum()==len(hits)
    # A multiplier rotates the character coefficients by chi(b).
    b=(min(hits)*pow(7,-1,q))%q
    assert b%16==1 and f[7*b%q]==1
    assert f[(7*(b+q//2))%q]==-1
    c=character_table_transform(f[r],False)/(q//2)
    assert np.max(np.abs(c[:,::2])) < 1e-14
    assert np.max(np.abs(c.sum(axis=1))) < 1e-14
    assert abs(np.sum(abs(c)**2)-4*len(hits)/q)<1e-12
    index=np.argwhere(r==b)[0]
    phase=np.exp(2j*np.pi*index[1]*(np.arange(q//4)/(q//4)))
    phase=np.stack([phase,(-1)**index[0]*phase])
    cb=character_table_transform(f[(r*b)%q],False)/(q//2)
    assert np.max(abs(cb-c*phase))<1e-10
    r=r.astype(float)
    # Gamma contribution 1/2*(psi((3+e)/2)-psi((2+e)/2)).
    z=L_ratio(3,r,q)-L_ratio(2,r,q)+np.array([1-log(2),log(2)-.5])[:,None]
    z[:,::2]=0
    w=log(7)*6/343
    spectral=np.sum(c*z)/w
    direct=sum(log(lambda_base(d))*(d-1)/d**3*f[d%q] for d in range(7,cut,16))/w
    cap=(1+log(cut-16))/(16*(cut-16)*w)
    assert abs(spectral-direct)<cap and abs(spectral.imag)<1e-10
    translated=np.sum(cb*z)/w
    assert .75<translated.real<1.25
    assert spectral.real <.25 if first(7,N)!=N else spectral.real>.75
    print('multiplier',b,'translated trace',translated.real)
    print('N',N,'forest size',len(hits),'L trace',spectral.real,'prime partial',direct,'tail <=',cap)
if __name__=='__main__':
    tail_proof()
    for t in [6,9,12,15]: check(t)
