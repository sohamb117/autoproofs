"""Exact small checks for table_forms.md. No geometric theorem is tested."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import prod

def det(A):
    A=[row[:] for row in A]
    v=F(1)
    for i in range(len(A)):
        j=next((j for j in range(i,len(A)) if A[j][i]),None)
        if j is None:return F(0)
        if j!=i:v=-v;A[i],A[j]=A[j],A[i]
        v*=A[i][i]
        for j in range(i+1,len(A)):
            c=A[j][i]/A[i][i]
            for l in range(i,len(A)):A[j][l]-=c*A[i][l]
    return v

def forms(shape):
    # Log differential rows use log coordinates for the torus.
    sizes=[s for pair in shape for s in pair]
    factors=[[F(1)]+[F(2*i+j+3,i+j+2) for j in range(s-1)] for i,s in enumerate(sizes)]
    scales=[F(2*j+3,j+1) for j in range(len(shape))]
    sums=[scales[j]*sum(factors[2*j])*sum(factors[2*j+1]) for j in range(len(shape))]
    total=sum(sums)
    slots=[(i,k) for i,s in enumerate(sizes) for k in range(1,s)]
    for idx,(a,b) in enumerate(shape):
        for row,col in product(range(a),range(b)):
            g=(idx+1)%len(shape)
            keys=slots+[(-1,j) for j in range(len(shape)) if j!=g]
            I=[[F(k==h) for h in keys] for k in keys]
            mat=[l[:] for l in I]
            # For the chosen factor use dlog(u_k/U), omitting chosen coordinate.
            for i,omit in [(2*idx,row),(2*idx+1,col)]:
                f=factors[i]
                for k,l in enumerate([l for l in range(len(f)) if l!=omit],1):
                    mat[keys.index((i,k))]=[F(h==l)-f[h]/sum(f) if s==i else F(0) for s,h in keys]
            if len(shape)>1:
                mat[keys.index((-1,idx))]=[sums[k]/total if s==-1 else sums[s//2]/total*factors[s][k]/sum(factors[s]) for s,k in keys]
            x=scales[idx]*factors[2*idx][row]*factors[2*idx+1][col]
            assert abs(det(mat))==x/total
    return sum(a*b for a,b in shape)

def pack(n,W):
    bins=defaultdict(list)
    for i in range(n):bins[(i//W,(i*i+3*i)%17)].append(i)
    tables=defaultdict(list)
    for (_,c),indices in bins.items():
        for i,j in zip(indices[::2],indices[1::2]):
            tables[j-i].append((F((1+c)*2**i,3**i),F((1+c)*2**j,3**j)))
    used=0
    for gap,cols in tables.items():
        for u,v in cols:
            assert v==u*F(2,3)**gap and cols[0][0]*v==cols[0][1]*u
            used+=2
    assert n-used<=17*((n+W-1)//W)
    return used,len(tables)

if __name__=='__main__':
    shapes=[[(2,2)],[(2,2),(1,1)],[(2,3),(2,2),(1,1)],[(1,1)]*4,[(3,4),(2,5)]]
    print('log determinant checks',sum(forms(s) for s in shapes))
    print('packed positions and tables',pack(3000,130))
