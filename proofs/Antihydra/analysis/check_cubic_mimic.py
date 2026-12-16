"""Exact finite counterexample for other multipliers. Requires gmpy2."""
from gmpy2 import mpz
from hashlib import sha256
N=10**6
L=10000
r=550000
h=315000
s=9000
v=2**mpz(321700)-17

def digits(x,m):
    a=bytearray()
    for i in range(m):
        a.append(int(x&1))
        x+=(x+1)>>1
    return a

def D(a):
    if len(a)==1:return mpz(a[0]),mpz(3)
    j=len(a)//2
    x,p=D(a[:j]); y,q=D(a[j:])
    return q*x+(y<<j),p*q

def generate():
    y=v
    diff=bytearray()
    for i in range(r):
        j=int(y%3)
        diff.append(j==2)
        y=(2*y+1)//3
    assert y==1
    w=digits(mpz(7),L)+bytes([1])*6001+diff[::-1]
    m=len(w)
    z,p=D(w)
    u=mpz(1)<<(m+h+s)
    a=(((v-(pow(mpz(3),-h,mpz(1)<<s)<<h))<<m)-z)*pow(7*p,-1,u)%u
    return a,m

def verify(a,m):
    assert a%2**L==1 and 1<a<2**890001
    d=7*a;gap=mpz(0)
    balance=0; minimum=N
    signed=0;odds=0
    for i in range(m+h+s):
        p=int(d&1)
        u=int((d-gap)&1)
        c=(i==L+6000)
        assert not c or u==1
        balance+=3*p-1
        minimum=min(minimum,balance)
        signed+=1-3*(u-2*c)
        gap=(3*gap+p-u+2*c)//2
        d+=(d+1)>>1
        if i+1==m:
            assert gap==v
            pre=balance,signed
        if i+1==m+h:
            assert d-gap>0 and signed>2*(N-m-h)
            cut=balance,signed
        if i>=m+h:odds+=u
    assert minimum>=0 and balance>=N-m-h-s
    assert odds==s and (64+s)>2*64**2
    print('multiplier bit length and big-endian SHA256',a.bit_length(),sha256(int(a).to_bytes((a.bit_length()+7)//8,'big')).hexdigest())
    print('at split end, before arbitrary continuation, final checked balance, minimum, eligible odds:',pre,cut,balance,minimum,odds)
if __name__=='__main__':verify(*generate())
