"""Exact toy interpolation, seed identities and integer bounds for local_groups.md."""
from itertools import combinations, product
from math import prod,comb,gcd
from fractions import Fraction as F
p=1000003

def digits(n,x=7):
    w=[]
    for _ in range(n):
        w.append(x%2)
        x=(3*x+w[-1])//2
    J=max(i for i,b in enumerate(w) if b)
    v,r=divmod(x,3**(n-1-J))
    M=[2**i*3**(J-i) for i in range(J+1)]
    vals=[(1+w[i])*M[i] for i in range(J+1)]
    vals[-1]+=2**(J+1)
    seed=6*3**(J+1)
    assert r==0 and seed+sum(vals)==(1<<n)*v
    assert seed>sum(vals) and vals[-1]==4*M[-1]
    return w[:J+1],M,vals,seed
for n in range(1,401):
    digits(n)

def v3(x):
    assert x>0
    k=0
    while x%3==0:
        x//=3
        k+=1
    return k

def rank(rows):
    b={}
    for r in rows:
        for j,c in enumerate(r):
            if not c:continue
            if j not in b:
                inv=pow(c,-1,p)
                b[j]=[(x*inv)%p for x in r]
                break
            r=[(x-c*y)%p for x,y in zip(r,b[j])]
    return len(b)

def test(q,D):
    # Reduced-scale example with 5 digit blocks, 3 mask positions and
    # four blocks consumed on expensive choices. Last left group gets rest.
    w,M,v,seed=digits(q*21)
    H=seed+sum(v)
    def visit(t,incoming,j,budget):
        if j==1:
            yield [seed+sum(v[:t])+incoming]
            return
        left=t-5
        sets=[[a for a in range(left,left+3) if w[a]==b] for b in range(2)]
        masks=list(product(*(combinations(s,len(s)//2) for s in sets)))
        vals=[incoming+sum(v[left:t])-sum(M[a] for g in mask for a in g)
              for mask in masks[:2]]
        for i in range(budget//j+1):
            old=t-20
            if len(vals)>budget//j:break
            amount=sum(M[old+k] for k in range(15) if (i>>k)&1)
            vals.append(incoming+sum(v[old:t])-amount)
        assert len(set(vals))==len(vals) and len({v3(x) for x in vals})==1
        for r in range(budget//j+1):
            start=left if r<2 else t-20
            value=vals[r]
            new=incoming+sum(v[start:t])-value
            assert new>=0 and start>=0
            for row in visit(start,new,j-1,budget-r*j):
                assert min(map(v3,row))>v3(value)
                yield row+[value]
    basis=[f for f in product(*(range(D//i+1) for i in range(2,q+1)))
           if sum(i*z for i,z in enumerate(f,2))<=D]
    rows=[]
    for row in visit(len(w),0,q,D):
        assert sum(row)==H and row[0]>sum(row[1:]) and len(set(row))==q
        assert gcd(*row)%3
        e=[1]+q*[0]
        for x in row:
            for j in range(q,0,-1):
                e[j]=(e[j]+x*e[j-1])%p
        rows.append([prod(pow(x,k,p) for x,k in zip(e[2:],f))%p for f in basis])
    assert rank(rows)==len(basis)==len(rows)
    print('q, D, symmetric rank',q,D,len(rows))
for q,D in [(3,16),(4,18),(5,17),(6,15)]:
    test(q,D)

# The central masks and their probability bound, uniformly by type.
for B in range(1,101):
    for f in range(B+1):
        zero=(B-f)//2
        two=(f+1)//2
        assert comb(B-f,zero)*comb(f,two)*(B+1)**2>=2**B
        prob=F(2,5)**zero*F(1,10)**two*F(1,2)**(B-zero-two)
        assert prob**2*5**B*2**(2*f+4)>=1
# Exact binary log bounds and cutoff comparisons.
assert 2**1585>3**1000 and 2**5849<(F(3,2))**10000
assert F(5)**500<2**1161 # half log_2 5 < 1.161
assert F(93,100)+F(1577,1000)*F(4,100)+F(4,65536)<F(994,1000)
L=65536
assert (3*(L+25)*10**8)**2000 < (25*108)**2000*2**L
assert (72*L**2*10**9)**1000<2**(6*L)
assert F(18*8*12,10**7)+F(2,10**9)<F(2,10000)
assert 1-F(585,100000)-F(988,1000)-F(202,1000000)>F(5,1000)
print('400 seed identities, 5150 mask types and numerical margins passed')
def obstruction(q,D):
    L=2*D+4
    A=2**L
    basis=[f for f in product(*(range(D//i+1) for i in range(2,q+1)))
           if sum(i*z for i,z in enumerate(f,2))<=D]
    rows=[]
    for f in basis:
        t=[0]*(q+1)
        t[q]=1
        for j in range(q,1,-1): t[j-1]=t[j]*3**f[j-2]
        row=[(A-t[1])*A**(q-2)]
        row.extend((A*t[j-1]-t[j])*A**(q-1-j) for j in range(2,q))
        row.append(t[q-1])
        assert sum(row)==A**(q-1) and gcd(*row)==1
        assert all(y>x>0 for y,x in zip(row,row[1:]))
        h=len(set(f[:-1]))
        assert h*(h-1)*(h+4)//6<=D
        e=[1]+[0]*q
        for x in row:
            for j in range(q,0,-1):
                e[j]=(e[j]+x*e[j-1])%p
        rows.append([prod(pow(x,k,p) for x,k in zip(e[2:],g))%p for g in basis])
    assert rank(rows)==len(rows)
    print('unrestricted q,D,rank',q,D,len(rows))
for q,D in [(3,10),(4,15),(5,15),(6,13)]:
    obstruction(q,D)
for h in range(1,400):
    assert sum(i*(h+1-i) for i in range(2,h+2))*6==h*(h-1)*(h+4)
assert F(16,100)*6*F(101,100)**3<1
