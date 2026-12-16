"""Elementary checks for periodic_family.md. Standard Python only."""
from fractions import Fraction as F
from itertools import product,combinations
from math import prod

def det(rows):
    if not rows:return 1
    return sum((-1)**i*v*det([r[:i]+r[i+1:] for r in rows[1:]]) for i,v in enumerate(rows[0]))

def check(m,b,lengths,words):
    assert len(lengths)==len(words)>m
    J=sum(lengths)-1
    M=[2**i*3**(J-i) for i in range(J+1)]
    c=0;rows=[[6*3**(J+1)]+[0]*m];tags={}
    for j,(L,w) in enumerate(zip(lengths,words)):
        assert b<L and w<2**L
        row=[sum(M[c+i]*(1+((w>>i)&1)) for i in range(L))]+[0]*m
        if j==len(lengths)-1:row[0]+=2**(J+1)
        rows.append(row)
        scale=2**c*3**(J-c-b+1)
        rows[-2][1+j%m]+=scale
        row[1+j%m]-=scale
        if j!=len(lengths)-1:
            tags.setdefault((L,w,j%m),[]).append((len(rows)-1,c))
        c+=L
    H=sum(row[0] for row in rows)
    assert all(sum(row[i] for row in rows)==0 for i in range(1,m+1))
    assert any(det(list(t)) for t in combinations(rows,m+1))
    repeated=0
    for g in tags.values():
        for (i,s),(j,t) in combinations(g,2):
            assert [a*2**(t-s) for a in rows[i]]==[a*3**(t-s) for a in rows[j]]
            repeated+=1
    assert repeated
    V=[sum(((x>>k)&1)*2**k*3**(b-k-1) for k in range(b)) for x in range(2**b)]
    assert len(set(V))==2**b
    tuples=set()
    for p in product(V,repeat=m):
        X=tuple(r[0]+sum(a*z for a,z in zip(r[1:],p)) for r in rows)
        assert sum(X)==H and min(X)>0
        tuples.add(X)
    assert len(tuples)==2**(m*b)
    return repeated,len(tuples)

def differential():
    # In the extension step y_last = L - sum y_i.
    for r in range(1,7):
        y=list(range(3,r+3))
        last=7
        mat=[[F(i==j)+F(y[j],last) for j in range(r)] for i in range(r)]
        assert det(mat)==F(sum(y)+last,last)
        for i in range(r):
            mat=[[F(i1==j) if i1!=i else -F(y[j],last) for j in range(r)] for i1 in range(r)]
            assert det(mat)==-F(y[i],last)
    print("log differential tests passed")
if __name__=='__main__':
    for m in range(1,5):
        print(m,check(m,3,[5,6]*(2*m+1),[7,9]*(2*m+1)))
    differential()
    assert F(9183,9250)<F(993,1000)
    assert F(58,100)*F(1585,1000)<F(925,1000)
    assert F(925,1000)+F(7,100)<1
