"""Integer certificates and small exhaustive checks for short_pressure.md."""
from check_projection import rectangle, logs
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

L,d,r=2**38,65536,52000

def certificate():
    assert 153**2000 < (1<<1230)*100**2000
    for i in (0,d//2):
        print("extra bits",rectangle(L+i+d//2,r+d-i,d//2,d-i+4),flush=True)
    for q,v,gain in [(F(1,64),F(37,25),1028),(0,F(153,100),3061)]:
        u=1/v+q*v
        # Fourth power cancels (1+u) denominators.
        terms=[(F(4*(d+r),3),v),(d,(1+u*u)**2+2*u*u),(2*r,1+u*u)]
        lo,hi=[sum(n*logs(t)[i] for n,t in terms)-4*d for i in (0,1)]
        assert -4*(gain+1)<lo<hi<-4*gain
        print("saving",gain,flush=True)

def small():
    # Same fixed signs on both trajectories. Check actual projections.
    count=hits=0
    for f in (2,4,6):
        h=f//2
        R=2*h+2
        for ell in range(9,31):
            for signs in product((-1,1),repeat=f):
                groups=defaultdict(list)
                for z in range(2**f):
                    x=7+7*3**ell*z
                    w=[]
                    for s in signs:
                        w.append(x%2)
                        x=(3*x+s*w[-1])//2
                    groups[x%2**R].append(tuple(w))
                assert len(set(sum(groups.values(),[])))==2**f
                C={tuple(i-j for i,j in zip(x,y)) for g in groups.values() for x,y in product(g,repeat=2)}
                if any(len({c[i:i+h] for c in C})!=len(C) for i in (0,h)):
                    continue
                u=F(2,3)
                S=sum(sum(u**sum(w) for w in g)**2 for g in groups.values())
                assert S<=((1+u*u)**2+2*u*u)**h
                count+=1
                hits+=len(C)>1
    assert hits
    print("small projection cases",count,"nontrivial",hits)

if __name__=='__main__':
    certificate()
    small()
