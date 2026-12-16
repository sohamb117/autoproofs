"""Check the carry lemma, binary unit prescription and four-part partitions."""
from itertools import product,combinations
from math import gcd

def order(x):
    assert x
    return (x&-x).bit_length()-1

def labels(positions,D,R=64):
    p=1
    while R**p<=max(positions): p+=1
    G=16*(D+1)**2
    S=4*(D+1)*p*R*R+1
    def label(i):
        ds=[(i//R**j)%R for j in range(p)]
        return sum(x*x for x in ds)+S*sum((4*(D+1)*x//R)*G**j for j,x in enumerate(ds))
    return {i:label(i) for i in positions}

def test_colors():
    count=0
    for D in [2,3,5,8]:
        lab=labels(range(1024),D)
        for a in range(1,D):
            for b in range(1,D-a+1):
                if gcd(a,b)>1:continue
                for step in range(1,1024//(a+b)+1):
                    for i in range(0,1024-(a+b)*step,13):
                        j=i+b*step;k=i+(a+b)*step
                        assert a*lab[i]+b*lab[k]!=(a+b)*lab[j]
                        count+=1
    print('weighted triples',count)

def orbit(n,D,h):
    x=7
    w=[]
    for i in range(n):
        w.append(x&1)
        x=(3*x+x%2)//2
    J=n-1-w[::-1].index(1)
    H=(x//3**(n-1-J))<<n
    N=order(H)
    lab=labels(range(n),D)
    L=h+2*D+8
    t=L+4+(6*D*(max(lab.values())+1)).bit_length()
    K=L+D*t+1
    M=(D+1)*K
    starts=list(range((N-K)%M,J+1-M,M))
    print(n,M,starts); assert 3<=len(starts)<=7
    groups=[6*3**(J+1)]+[0]*len(starts)
    end=starts+[J+1]
    groups[0]+=sum((1+w[i])*2**i*3**(J-i) for i in range(starts[0]))
    for j,s in enumerate(starts,1):
        u=pow(5,lab[s]<<L,2**t)
        partial=0
        for i in range(s,end[j]):
            m=(1<<(i-s))*3**(J-i)
            e=((partial+(1+w[i])*m-u)>>(i-s))&1 if i<s+t else 0
            partial+=(1+w[i]-e)*m
            groups[j-1]+=e*(m<<s)
        assert partial%2**t==u
        groups[j]+=partial<<s
    groups[-1]+=2**(J+1)
    assert sum(groups)==H and min(groups)>0
    groups.append(-H)
    seen=set()
    ties=0
    for parts in product(range(4),repeat=len(groups)):
        if parts[0]!=3 or len(set(parts))!=4:continue
        X=tuple(sum(v for v,z in zip(groups,parts) if z==j) for j in range(3))
        if X in seen: continue
        seen.add(X)
        I=[order(x) for x in X]
        assert len(set(I))==3
        for i,x in zip(I,X):
            if i!=N:
                assert i in starts and (x>>i)%2**t==pow(5,lab[i]<<L,2**t)
        levels={}
        for a in range(D+1):
            for b in range(D+1-a):
                e=(a,b,D-a-b)
                key=sum(i*j for i,j in zip(e,I))
                levels.setdefault(key,[]).append(e)
        keys=sorted(levels)
        assert all(b-a>=K for a,b in zip(keys,keys[1:]))
        for row in levels.values():
            if len(row)<2: continue
            assert N not in I
            u,v=row[:2]
            delta=[i-j for i,j in zip(u,v)]
            vals=[x>>i for x,i in zip(X,I)]
            z=1
            for x,p in zip(vals,delta): z=z*pow(x,p,2**t)%2**t
            assert L<=order(z-1)<t
            ties+=1
    assert ties
    print(n,D,h,starts,len(seen),'triples',ties,'tied rows')
if __name__=='__main__':
    test_colors()
    orbit(1850,2,1)
    orbit(3700,3,3)
