"""Prime witnesses and full-prefix rank certificates. Standard library only."""
from check_path_rank import matrix
from check_window_rank import insert
from math import gcd

def vertices(n,u):
    d=7
    v=[(0,d),(0,d+1)]
    D=[d+u*(1<<n)]
    for i in range(n):
        w=d%2
        d=(3*d+w)//2
        D.append((3*D[-1]+1)//2)
        assert D[-1]==d+u*(1<<(n-i-1))*3**(i+1)
        v.append((i+1,d+1-w))
        assert (D[-1]+1-w)%3==(2 if w else 1)
    return v,D

def small(n):
    v,_=vertices(n,0)
    badset=[set() for _ in v]
    for j,(s,d) in enumerate(v):
        for i,(r,c) in enumerate(v[:j]):
            diff=abs(2**(s-r)*d-3**(s-r)*c)
            assert 0<diff<=3**(s-r)
            for p in [5,7,11,13,17,19,23,29,31]:
                if diff%p==0:
                    badset[i].add(p)
                    badset[j].add(p)
    ok=0
    for u in range(1,501):
        V=[d+2**(n-i)*3**i*u for i,d in v]
        for j,b in enumerate(V):
            for k,a in enumerate(V[:j]):
                s,d=v[j];r,c=v[k]
                assert (2**(s-r)*b-3**(s-r)*a)==2**(s-r)*d-3**(s-r)*c
                assert all(gcd(a,b)%p or p in badset[j] for p in [5,7,11,13,17,19,23,29,31])
        def witness(j):
            a=V[j]
            p=2
            while p*p<=a:
                parity=0
                while a%p==0:
                    a//=p
                    parity^=1
                if parity and p>3 and all(i==j or z%p for i,z in enumerate(V)):return True
                p+=1
            return a>3 and all(i==j or z%a for i,z in enumerate(V))
        ok+=all(witness(j) for j in range(len(V)))
    print('private primes',n,ok,'of 500')

def check(n,u):
    v,D=vertices(n,u)
    cols,last=matrix(D,10**6,n+32)
    both,A,B={},{},{}
    for i,(a,b) in enumerate(cols):
        insert(both,a);insert(both,b)
        insert(A,a);insert(B,b)
        assert len(both)==i+1
        assert bool(a)==bool(D[i]&1) and bool(b)==(D[i]%2==0)
    assert len(A)==sum(d%2 for d in D[:-1])
    print('prefix',n,'shift',u,'joint',len(both),'A',len(A),'B',len(B),'last prime',last)
if __name__=='__main__':
    for n in (8,12,16):small(n)
    for n in (64,256,1024):check(n,1)
