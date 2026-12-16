"""Exact CRT construction of first failures with a repeated cyclotomic factor."""
from math import gcd

def switches(length):
    x=8
    last=0
    S=[]
    score=0
    for i in range(length):
        if x%2!=last:
            S.append(i)
        last=x%2
        score+=2-3*last
        assert score>=0
        x=3*x//2
    if last: S.append(length)
    return S

def construct(a,S,m):
    assert S[0]==0 and len(S)%2==1 and m%2==0
    B=S[-1]
    score=2*a
    for j,(s,t) in enumerate(zip(S,S[1:])):
        assert t>s
        score+=(2 if j%2 else -1)*(t-s)
        assert score>=0
    d=score+1
    n=a+B+d
    g=9**m-6**m+4**m
    assert gcd(g,42)==1
    D=1
    for i,(s,t) in enumerate(zip(S,S[1:])):
        D=D*3**(t-s)-(-1)**i*(1<<t)
    assert D%g**2==0
    M=1<<(B+d)
    h=(D//g**2)*pow(3**(a+B),-1,M)%M
    h+=M*((pow((1<<a)*g*g,-1,7)-h)*pow(M,-1,7)%7)
    u=h*g*g
    x=u<<a
    assert x%7==1 and x%2==0
    H=3**(a+B)*u
    v,rem=divmod(H-D,M)
    assert rem==0 and v%g**2==0 and 0<v and H>M*v
    assert 7*H*g**2>u*v
    score=0
    j=0
    for i in range(n):
        if j<len(S) and i==a+S[j]: j+=1
        assert x%2==j%2
        score+=2-3*(x%2)
        assert score>=0 if i<n-1 else score==-1
        x=3*x//2
    assert x-1==3**d*v
    if m<=100:
        assert H**100*g**303>(6*u*v)**101
    else:
        assert 100*(H.bit_length()-1)+303*(g.bit_length()-1)>101*(6*u*v).bit_length()
    return len(S)+1,n,u.bit_length(),g.bit_length()

for m in range(2,82,2):
    tail=[i*m for i in (0,1,2,5,6,7,10,11,12)]
    ans=construct(m,tail,m)
print("40 ten-run first failures checked, last (runs,n,u bits,g bits)",ans)
for length in (4,10,100,300,1000):
    Q=[s-3 for s in switches(length)]
    for m in [2*length,4*length]:
        S=[j*m+s for j in (0,3,9,12) for s in Q]
        S.extend(j*m for j in (13,14,15,18,19,20,23,24,25))
        ans=construct(3,S,m)
        print(length,m,ans)
