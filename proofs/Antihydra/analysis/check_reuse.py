"""Verify overlap, complement, and interval-union operations on binary words."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
a=Q(2,3)

@lru_cache(None)
def val(w):
    if not w:return Q(0)
    return Q(w[0],3)+a*val(w[1:])

def flip(w):
    return tuple(1-x for x in w)

def verify(w,m,complement):
    starts={}
    found={}
    for i in range(len(w)-m+1):
        s=w[i:i+m]
        for v in ([s,flip(s)] if complement else [s]):
            if v in starts:
                found[i]=(starts[v],v!=s)
                break
        else:starts[s]=i
    union=set(i+t for i in found for t in range(m))
    if found:assert len(union)>=len(found)+m-1
    taken=set()
    targets=[]
    for i in sorted(found):
        if i in taken:continue
        end=i
        while True:
            r=max(j for j in found if j<=end)
            if r+m<=end:break
            target=(end,r+m,end-r+found[r][0],found[r][1])
            targets.append(target)
            taken.update(range(end,r+m))
            end=r+m
    assert taken==union and len(targets)*m<=2*len(w)
    for l,r,s,inv in targets:
        p=l-s
        assert p>0
        u=w[s:l]
        if inv:u=flip(u)
        b=u+flip(u) if inv else u
        k,t=divmod(r-l,len(b))
        assert w[l:r]==b*k+b[:t]
        assert val(flip(u))==1-a**len(u)-val(u)
        assert val(w[l:r])==val(b)*(1-a**(k*len(b)))/(1-a**len(b))+a**(k*len(b))*val(b[:t])
    return len(targets),int(bool(found))

total=count=hits=0
for n in range(1,11):
    for w in product((0,1),repeat=n):
        for m in range(1,n+1):
            for inv in (False,True):
                t,h=verify(w,m,inv)
                total+=1;count+=t;hits+=h
print('test cases, disjoint targets, nonempty unions',total,count,hits)
d=7;w=[]
for n in range(1,401):
    w.append(d%2)
    d=(3*d+d%2)//2
    assert 7+val(tuple(w))==a**n*d
for m in (4,6,8,10,12,14,16,18):
    print(m,len(set(tuple(w[i:i+m]) for i in range(401-m))))
