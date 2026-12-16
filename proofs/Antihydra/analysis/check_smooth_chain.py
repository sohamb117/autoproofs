"""Finite algebra and interpolation tests. The asymptotic GRH bounds are separate."""
from math import prod,gcd
from itertools import combinations
B=2**15
def smooth(x):
    for p in range(2,501):
        while x%p==0:x//=p
    return x==1
def rank(rows,p=1000003):
    basis={}
    for row in rows:
        for i,a in enumerate(row):
            if a%p==0:continue
            if i not in basis:
                basis[i]=[t*pow(a,-1,p)%p for t in row]
                break
            row=[(x-a*y)%p for x,y in zip(row,basis[i])]
    return len(basis)
def test(n,starts):
    x=7
    w=[]
    for _ in range(n):
        w.append(x%2)
        x=(3*x+x%2)//2
    J=max(i for i,b in enumerate(w) if b)
    D=[2**i*3**(J-i) for i in range(J+1)]
    H=7*3**(J+1)+sum(b*y for b,y in zip(w,D))
    assert H*3**(n-1-J)==2**n*x
    starts=starts+[J+1]
    size=4
    def build(i,suffix):
        if i<0:
            yield suffix
            return
        s,e=starts[i:i+2]
        d=e-s
        S=sum(w[s+j]*2**j*3**(d-j) for j in range(d))
        count=0
        for t in range(B//8+1,B//4,2):
            if suffix:
                if t%3!=1:continue
                z=B*S+3**d*t-2**d*suffix[0]
                assert z%6 in (1,5)
                assert (z-B*S+2**d*suffix[0]-3**d)%3**(d+1)==0
                assert 2**s*3**(J-e)*z==B*sum(w[j]*D[j] for j in range(s,e))+D[s]*t-D[e]*suffix[0]
                if not smooth(z):continue
            elif t%3==0 or (d==1 and (t-B)%3):continue
            yield from build(i-1,[t]+suffix)
            count+=1
            if count==size:break
        assert count==size
    rows=[]
    q=len(starts)
    cols=list(combinations(range(q+size-2),size-1))
    for t in build(q-2,[]):
        moves=[0]+[v*D[i] for v,i in zip(t,starts)]+[0]
        entries=[7*3**(J+1)]+[sum(w[i]*D[i] for i in range(s,e)) for s,e in zip(starts,starts[1:])]
        y=[B*u+a-b for u,a,b in zip(entries,moves,moves[1:])]
        assert min(y)>0 and sum(y)==B*H and y[-1]%3 and gcd(*y)<=21*B
        rows.append([prod(y[j-k] for k,j in enumerate(col)) for col in cols])
    assert len(rows)==size**(q-1) and rank(rows)==len(cols)
    print(n,J,starts,len(rows),len(cols))
for n in (19,21,26,29):
    test(n,[0,6,12])
# All binary blocks through length nine, including internal zeros.
for d in range(6,10):
    for word in range(1<<d):
        S=sum(((word>>j)&1)*2**j*3**(d-j) for j in range(d))
        for v in (1,3,5):
            if (B*S//3-2**d*v)%3==0:continue
            for u in (1,3,5):
                z=B*S//3-2**d*v+3**d*u
                assert gcd(z,6)==1 and (z-B*S//3+2**d*v-3**d*(u%3))%3**(d+1)==0
test(26,[0,6,12,18,25])
