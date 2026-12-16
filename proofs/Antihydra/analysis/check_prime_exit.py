"""Lower certificates for rational squareclass ranks and a critical moment."""
from check_path_rank import matrix, insert
from check_harmonic import orbit
S=10**18
R=1259921049894873164
assert R**3<2*S**3<(R+1)**3

def check(seed,n):
    ds=[seed]
    for _ in range(n): ds.append((3*ds[-1]+1)//2)
    cols,p=matrix(ds,10**6,n+16)
    rank={}
    e=0
    for d,(a,_) in zip(ds,cols):
        insert(rank,a)
        e+=d&1
        assert len(rank)==e
    print('full rank',seed,n,e,p)

def total(seed,n):
    l=h=e=0
    for j,w in enumerate(orbit(seed,n)[1]):
        k,r=divmod(j,3)
        def term(x):
            return ((S**(2-r)*x**r)<<max(0,k-e))>>max(0,e-k)
        l+=term(R)
        h+=term(R+1)+1
        e+=w
    print(seed,n,l,h,'units of 1e-36')
    return l,h
if __name__=='__main__':
    check(7,512)
    check(21,16)
    assert total(7,100)[0]>4*S**2
    l,h=total(7,10**6)
    assert 40936618*S**2<10**7*l<10**7*h<40936619*S**2
    assert total(21,16)[0]>15*S**2
