"""Finite certificates for the rank bound. Python 3.9+ with no third-party packages."""
from functools import lru_cache
from math import isqrt

@lru_cache(None)
def three(n):
    return 3**n

def advance(x,n):
    if n<48:
        for _ in range(n):
            x=(3*x+1)//2
        return x
    m=n//2
    return advance(advance(x% (1<<m),m)+three(m)*(x>>m),n-m)

def primes(a):
    sieve=bytearray([1])*(2*a+1)
    for p in range(2,isqrt(2*a)+1):
        if sieve[p]:
            for j in range(p*p,2*a+1,p): sieve[j]=0
    return (i for i in range(a+1,2*a+1) if sieve[i])

def insert(B,v):
    while v:
        j=v.bit_length()
        if j not in B:
            B[j]=v
            return
        v^=B[j]

def matrices(orbit,start,rows):
    offsets=[8,12,18,27,-7,-11,-17,-26]
    cols=[[0]*6 for _ in orbit[:-1]]
    taken=0
    for p in primes(start):
        x=orbit[0]%p
        signs=[]
        for a in orbit:
            vals=[pow((x+b)%p,(p-1)//2,p) for b in offsets]
            if 0 in vals:break
            signs.append([int(v==p-1) for v in vals])
            x=(3*x+(a&1))*((p+1)//2)%p
        else:
            twist=int(pow(6,(p-1)//2,p)==p-1)
            for i,r in enumerate(cols):
                for j,k in enumerate((0,1,2,4,5,6)):
                    r[j]|=(signs[i][k]^signs[i+1][k+1]^twist)<<taken
            taken+=1
            if taken==rows:return cols,p
    raise ValueError("too few primes")

def check(N,h,base):
    t=N-h
    orbit=[advance(7,t)]
    for i in range(h):
        orbit.append((3*orbit[-1]+1)//2)
    e=sum(x%2 for x in orbit[:-1])
    ranks=[]
    both,p=matrices(orbit,base,3*h+32)
    joint={}
    for row in both:
        for v in row:insert(joint,v)
    assert len(joint)>=3*h-2
    for plus in (True,False):
        cols=[row[:3] if plus else row[3:] for row in both]
        for l in range(h):
            B={}
            c=0
            for r in range(l,h):
                c+=int((orbit[r]&1)==int(plus))
                for v in cols[r]:insert(B,v)
                assert len(B)<=3*c
                assert (len(B)+2)//3==c,(N,l,r,c,len(B))
        B={}
        for row in cols:
            for v in row:insert(B,v)
        ranks.append(len(B))
    print(N,h,e,ranks,'joint',len(joint),'last prime',p,'subintervals',h*(h+1)//2)
    return orbit,[row[:3] for row in both]

if __name__=='__main__':
    assert advance(7,100)==advance(advance(7,47),53)
    check(1000000,120,10**6)
    a,c=check(1005061,120,10**6)
    B={}
    for i in range(1,121):
        for v in c[-i]:insert(B,v)
        if 3*((len(B)+2)//3)>=i:
            print('first suffix certified from positive columns',i)
            assert i==60
            break
    else:raise AssertionError
