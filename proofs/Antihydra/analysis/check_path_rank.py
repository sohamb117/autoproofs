"""Rank certificates on the two unshifted trajectories."""
from check_window_rank import advance, primes, insert
from math import isqrt

def matrix(orbit,base,rows):
    cols=[[0,0] for _ in orbit[:-1]]
    count=0
    for p in primes(base):
        x=orbit[0]%p
        twist=int(pow(6,(p-1)//2,p)==p-1)
        signs=[]
        for a in orbit:
            if x==0 or x==p-1:break
            signs.append([int(pow(x+j,(p-1)//2,p)==p-1) for j in (0,1)])
            x=(3*x+(a&1))*((p+1)//2)%p
        else:
            for i,r in enumerate(cols):
                for j in (0,1):r[j]|=(signs[i][j]^signs[i+1][j]^twist)<<count
            count+=1
            if count==rows:return cols,p
    raise ValueError

def check(N,h,base):
    orbit=[advance(7,N-h)]
    for _ in range(h):orbit.append((3*orbit[-1]+1)//2)
    cols,p=matrix(orbit,base,h+32)
    joint,plus,minus={},{},{}
    first=0
    for i,(a,b) in enumerate(reversed(cols),1):
        insert(joint,a)
        insert(joint,b)
        insert(plus,a)
        insert(minus,b)
        if not first and 3*len(plus)>=i:first=i
    e=sum(x&1 for x in orbit[:-1])
    print(N,h,p,len(joint),len(plus),len(minus),e,first)
    assert len(joint)==h and len(plus)==e and len(minus)==h-e
    assert all(bool(a)==bool(d&1) and bool(b)!=bool(d&1) for (a,b),d in zip(cols,orbit))
    return first

if __name__=='__main__':
    check(1000000,999,10**6)
    assert check(1005061,1000,10**6)==60

def check_boundaries(n):
    from itertools import product
    from math import gcd
    for bits in product((0,1),repeat=n):
        base=(-sum(b*2**i*pow(3,-i-1,2**n) for i,b in enumerate(bits)))%(2**n)+2**n
        rep=[(0,base),(0,base+1)]
        paths=[[0],[1]]
        d=base
        edges=[]
        vals=[]
        for j,w in enumerate(bits,1):
            assert d%2==w
            k=1-w
            u=d+k
            d=(3*d+w)//2
            vals.append(6*u*(d+k))
            edges.append((paths[k][-1],len(rep)))
            paths[k].append(len(rep))
            rep.append((j,d+k))
        for a,(i,v) in enumerate(rep):
            for j,u in rep[a+1:]:
                gap=abs(2**(j-i)*u-3**(j-i)*v)
                assert 0<gap<=3**(j-i) and gcd(u,v)<=gap
        for mask in range(1,2**n):
            boundary=set()
            value=1
            for i,edge in enumerate(edges):
                if mask>>i&1:
                    boundary.symmetric_difference_update(edge)
                    value*=vals[i]
            assert boundary and len(boundary)%2==0
            for r in boundary:value*=rep[r][1]
            for p in (2,3):
                while value%p==0:value//=p
            assert isqrt(value)**2==value
    print('boundary checks',2**n*(2**n-1))

if __name__=='__main__':
    check_boundaries(8)
