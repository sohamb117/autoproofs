"""Finite checks of parse refinement and clustered forms."""
from itertools import product
from random import Random
from fractions import Fraction
from bisect import bisect_right

rng=Random(13711)
def parse(w,m):
    n=len(w);i=0; targets=[];seen={};loss=0
    while i+m<=n:
        k=w[i:i+m]
        if k not in seen:
            seen[k]=i;i+=1;continue
        p=i-seen[k]
        l=i
        if 8*p<m:
            p*= (m+8*p-1)//(8*p)
            assert p*4<m
            l+=p
        while l<i+m:
            r=min(l+p,i+m)
            assert l-p>=0 and r-p<=l and w[l:r]==w[l-p:r-p]
            targets.append((l,r,p));l=r
        for x in range(i,i+m):
            if x+m<=n:seen.setdefault(w[x:x+m],x)
        i+=m
    cuts={0,n}|{z for l,r,p in targets for z in (l,r)}
    for l,r,p in targets:
        for z in (l-p,r-p):
            while z not in cuts:
                cuts.add(z)
                step=next((s for x,y,s in targets if x<z<y),0)
                if not step:break
                z-=step
    nodes=sorted(cuts)
    lit=[];pieces={}
    for l,r in zip(nodes,nodes[1:]):
        j=next((j for j,(x,y,p) in enumerate(targets) if x<=l<r<=y),None)
        if j is None:
            pieces[l]=[(l,r-l,())];lit.append(l)
        else:
            p=targets[j][-1]
            assert l-p in cuts and r-p in cuts
            pieces[l]=[(u,t,H+(j,)) for z in nodes if l-p<=z<r-p for u,t,H in pieces[z]]
    assert len(lit)<=3*len(targets)+1
    pos=0
    for z in nodes[:-1]:
        for u,t,H in pieces[z]:
            assert pos==u+sum(targets[j][-1] for j in H)
            assert len(set(H))==len(H)
            assert w[pos:pos+t]==w[u:u+t]
            pos+=t
    assert pos==n
    return len(targets)

def cluster(g,W):
    r=len(g)
    a=Fraction(2,3)
    A=[sorted({sum(s*x for s,x in zip(p,g)) for p in product(range(j+1),repeat=r)}) for j in range(6)]
    starts=[0]+[v for u,v in zip(A[-1],A[-1][1:]) if v-u>W]
    def level(x):return bisect_right(starts,x)-1
    def first(S):
        return {level(x):x for x in reversed(S)}
    count=diff=neg=0
    for j in range(5):
        V=first(A[j+1]); U=first(A[j])
        for u,f in U.items():
            e=V[u]
            diff+=f!=e
            for h in A[1]:
                v=level(f+h)
                assert v>=u
                t=(f+h-V[v])-(f-e)
                assert a**t*a**V[v]==a**e*a**h
                count+=1; neg+=t<0
    return count,diff,neg

if __name__=='__main__':
    total=seg=0
    for n in range(1,11):
        for w in product((0,1),repeat=n):
            for m in range(1,n+1):
                total+=1;seg+=parse(w,m)
    for i in range(150):
        u=tuple(rng.randrange(2) for _ in range(rng.randrange(1,25)))
        w=(u*400)[:400]
        total+=1;seg+=parse(w,rng.randint(9,100))
    print('words/windows and nonoverlap targets',total,seg)
    stats=[cluster((rng.randint(1,18),rng.randint(20,65)),rng.randint(1,4)) for i in range(120)]
    print('terms, changed minima, negative shifts',tuple(map(sum,zip(*stats))))
