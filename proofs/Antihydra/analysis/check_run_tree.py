"""Exact checks of the run vertices, tree scores and product formula."""
from fractions import Fraction as Q
from math import log2, prod

def val(x,p):
    assert x
    k=0
    while x%p==0:
        k+=1
        x//=p
    return k

def tree(xs,p):
    edges=sorted(((val(xs[i]-xs[j],p),i,j) for i in range(len(xs)) for j in range(i)), reverse=True)
    labels=list(range(len(xs)))
    score=0
    for v,i,j in edges:
        a,b=labels[i],labels[j]
        if a!=b:
            labels=[a if t==b else t for t in labels]
            score+=v
    power=1
    count=0
    while True:
        power*=p
        gain=len(xs)-len({x%power for x in xs})
        if not gain: break
        count+=gain
    assert count==score
    return score

def check(seed,N,where,anchor=False):
    d=seed
    odd=0
    first=None
    runs=[]
    last=-1
    for i in range(N+1):
        w=d%2
        if last!=w:
            q=d+w
            assert q%3
            runs.append((i,q,val(q,2),odd,w))
            if len(runs)>1:
                j,u,r,_,z=runs[-2]
                assert j+r==i and q==u*3**r//2**r+1-2*z
        last=w
        odd+=w
        d=(3*d+w)//2
        if 3*odd<i+1 and first is None:
            first=i+1
            assert w==0 and runs[-1][2]>=1+3*runs[-1][3]-runs[-1][0]
    rows=[runs[i] for i in where]
    if anchor:
        assert seed==7 and rows[0][0]==0
        rows[0]=(0,7,0,0,1)
    T=rows[-1][0]
    den=3**T
    xs=[2**s*3**(T-s)*q for s,q,*_ in rows]
    assert len(set(xs))==len(xs)
    for (s,_,r,*_),x,y in zip(rows,xs,xs[1:]):
        s+=r
        assert 1<=3*abs(y-x)*3**s//(den*2**s)<=3
        assert abs(y-x)*3**s<=den*2**s
    primes=[p for p in range(5,200) if all(p%k for k in range(2,p))]
    W=prod(p**tree([0]+xs,p) for p in primes)
    star=prod(p**sum(val(x,p) for x in xs) for p in primes)
    R=sum(row[2] for row in rows)
    lhs=Q(xs[-1]*prod(abs(x-y) for x,y in zip(xs,xs[1:])),den**len(xs)*W)
    for x in xs: lhs*=Q(3**(T-val(x,3)),2**val(x,2))
    assert lhs<=Q((seed+1)*3**T, W*2**(T+R))*Q(2,3)**(R-rows[-1][2])
    print(seed,first, 'times',[r[0] for r in rows], 'run total',R,'star bits',round(log2(star),4),'tree bits',round(log2(W),4))
check(21,10,[0,1])
check(7,10000,[500,1000,1500,2000,2500,3000,3500,4000,4500])
for i in range(1,50):
    check(7,200,[0,i])
check(7,10000,[0,500,1000,1500,2000,2500,3000,3500,4000,4500],True)
