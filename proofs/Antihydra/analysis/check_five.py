"""Fixed-prime signs on shifted orbits and endpoint collision certificates."""
from check_harmonic import orbit
from check_window_rank import insert

def signbit(x,q):
    x%=q
    if not x:return 0
    while not x%5:x//=5
    return int(x%5 in (2,3))

def vertices(bits,q,x):
    left,right=x%q,(x+1)%q
    yield left,right
    third=pow(3,-1,q)
    step=third
    for w in bits:
        if w:left=(left+step)%q
        else:right=(right-step)%q
        step=2*third*step%q
        yield left,right

def small():
    for x in range(1,65):
        h=20
        bits=orbit(x,h)[1]
        for q in [5,25,125]:
            B=[{},{}]
            prev=None
            mult=x if x%5 else 1
            v=list(vertices(bits,q,x))
            pts=[set(),set()]
            for i in range(h+1):
                col=[0,0]
                for z in range(q):
                    d=x+mult*(1<<h)*z
                    for _ in range(i):d=(3*d+1)//2
                    for j in (0,1):
                        assert (pow(2*pow(3,-1,q),i,q)*(d+j)-mult*(1<<h)*z)%q==v[i][j]
                        col[j]|=signbit(d+j,q)<<z
                for j in (0,1):
                    pts[j].add(v[i][j])
                    if prev is not None:insert(B[j],prev[j]^col[j])
                    assert len(B[j])==len(pts[j])-1
                prev=col
    print('exhaustive row checks passed')

def scan(x,h,k):
    bits=orbit(x,h)[1]
    q=5**k
    seen=set()
    first_drop=first_fail=first_actual=0
    e=0
    for i,(left,_) in enumerate(vertices(bits,q,x)):
        if i:e+=bits[i-1]
        seen.add(left)
        rank=len(seen)-1
        if rank<e and not first_drop:first_drop=i
        if 3*rank<i and not first_fail:first_fail=i
        if 3*e<i and not first_actual:first_actual=i
    print(x,h,k,q,e,rank,first_drop,first_fail,first_actual,flush=True)
    return rank,first_drop,first_fail

if __name__=='__main__':
    small()
    assert scan(21,16,2)[2]==4
    assert scan(7,10**6,8)==(282133,301,680440)
    assert scan(7,10**6,9)==(440856,6310,0)
    assert scan(7,10**6,16)==(499500,131896,0)
    assert scan(7,10**6,17)==(499501,0,0)

def multi(x,h,ps):
    bits=orbit(x,h)[1]
    basis={}
    cols=[0]*(h+1)
    off=0
    for p in ps:
        for i,(a,_) in enumerate(vertices(bits,p,x)):
            cols[i]|=1<<(off+a)
        off+=p
    e=0
    first=0
    for i,w in enumerate(bits):
        e+=w
        insert(basis,cols[i]^cols[i+1])
        assert len(basis)<=e
        if len(basis)<e and not first:first=i+1
    print('stack',x,h,ps,e,len(basis),first)
    return e-len(basis)

if __name__=='__main__':
    for p in [5,11,13,19,29,37,101,107,109,131,139]:
        assert pow(2,(p-1)//2,p)==p-1
        for i in range(p):
            u=pow(i,(p-1)//2,p)==p-1
            v=pow((p+1)//2*i,(p-1)//2,p)==p-1
            assert (u^v)==bool(i)
    for q in (5,25,125):
        for i in range(q):
            assert (signbit(i,q)^signbit((q+1)//2*i,q))==int(i!=0)
    for j,r in enumerate([99,202,306,399],1):
        assert multi(7,800,[101,107,109,131][:j])==399-r
