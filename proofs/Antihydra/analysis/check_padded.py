"""Integer-only tests of the proposed unrestricted bound in pulses.md."""
from bisect import bisect_left
from functools import lru_cache
from math import factorial,prod
from check_pulses import certificate,cost,sums

N=10**6
assert certificate(N,N+N//64)[1]==123584

@lru_cache(None)
def block(d):
    w=[]
    for i in range(16):
        w.append(d&1)
        d=(3*d+(d&1))//2
    return bytes(w),d

def bits(n):
    d=7
    w=bytearray()
    for _ in range(n//16+1):
        t,r=block(d&65535)
        w.extend(t)
        d=(d>>16)*3**16+r
    return w[:n]

@lru_cache(None)
def factors(x):
    assert x>0
    p=2
    out=set()
    while p*p<=x:
        if x%p==0:
            out.add(p)
            while x%p==0:x//=p
        p+=1
    if x!=1:out.add(x)
    return out

# Enclose 10^6 log2(3/2) in (584962,584963).
assert (1<<1584962)<3**1000000<(1<<1584963)
def ge(m,k,t):
    # sign of m*log2(3/2)+k-t/10000
    if m<0:return not ge(-m,-k,-t)
    if not m:return 10000*k>=t
    assert m*584962+10**6*k>=100*t or m*584963+10**6*k<=100*t
    return m*584962+10**6*k>=100*t

@lru_cache(None)
def local(w,L):
    w=w.rstrip(bytes([0]))
    m=len(w)
    vals=[b*2**j*3**(m-1-j) for j,b in enumerate(w)]
    S=sum(vals);P=set()
    if ge(m,sum(w),L-27550):
        p=next(j for j in range(m) if ge(2*(j+1)-m,2*sum(w[:j+1])-sum(w),0))
        assert 3<=p<m-1
        for t in range(3):
            y=t*2**p*3**(m-1-p)+sum(vals[p+1:])
            assert y%8==0
            P.update(factors(y),factors(S-y))
    else:
        for t in range(1,4):P.update(factors(27*S-t*2**(m+2)))
    return P

def test(real,w,L):
    J=N-4
    assert len(w)==N and w[0] and w[J] and not any(w[J+1:])
    D=L-23775
    Q=9183*N//D+3
    B=factorial(Q).bit_length()-5*Q
    S=sums[bisect_left(cost,L)]
    # Check the alternative L is also affordable in the original reduction.
    assert 994000*N-404*S-800000000-10**6*B > 1000*N
    P={2,3,7};s=None;M=0;k=0;score=0;first=None
    match=next(i for i in range(N) if w[i]!=real[i])
    for i,b in enumerate(w):
        score+=3*b-1
        if score<0 and first is None:first=i+1
        if s is None:
            if not b:continue
            s=i
        k+=b
        if i==J or ge(i-s+1,k,2*D):
            P.update(local(bytes(w[s:i+1]),L))
            M+=1;k=0;s=None
    q=2*M+1
    assert 20*q<=2*N
    r=prod(P).bit_length()
    # log H <= 3 + 1.585*(J+1), gcd after clearing 27 at most 27*7
    # log H* >= log H - 3, log R* <= r + log H - match
    h=3+(1585*(J+1)+999)//1000
    margin=(101*(match-r)-h)//100-3-factorial(q).bit_length()+5*q
    print('L, count, first, match, q, radical bits, margin',L,sum(w),first,match,q,r,margin,flush=True)
    return (sum(w),first,match,q,r,margin)

if __name__=='__main__':
    real=bits(N)
    def padded(c):
        end=marks[c-1]+1
        return real[:end]+bytes(N-4-end)+bytes([1,0,0,0])
    marks=[i for i,w in enumerate(real) if w]
    assert test(real,padded(135000),123584)==(135001,405001,270508,27563,22367,5773)
    assert test(real,padded(333332),137735)==(333333,N,668132,60247,63275,26557)
    for c,L in [(135000,123584),(332333,137735)]:
        print('next digit',marks[c], 'prev',marks[c-1])
    m=marks[332333]
    w=real[:m]+bytes(N-m)
    places=[m+(N-4-m)*j//1000 for j in range(1,1001)]
    for p in places:w[p]=1
    print('gaps',min(b-a for a,b in zip([m]+places,places)),max(b-a for a,b in zip([m]+places,places)))
    print('real max gap',max(b-a for a,b in zip(marks,marks[1:332333])))
    expected=(333333,N,666048,62061,63260,4694)
    assert test(real,w,137735)==expected
    # 32 choices per movable late one. The latest path has the lowest prefix scores.
    late=real[:m]+bytes(N-m)
    for p in places[:-1]:late[p+31]=1
    late[N-4]=1
    assert test(real,late,137735)==expected
    assert all(333<=b-a<=334 for a,b in zip([m]+places,places))
    assert max(b-a for a,b in zip(marks,marks[1:332333]))<=21
    assert ge(41,1,2*(137735-23775))
    assert marks[332332]==m-2
    assert 32**999==2**4995
