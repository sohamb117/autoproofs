"""Exact tests of first-failure square construction."""
from math import gcd
base='1111110000100010010010000000001111001110000001001000000010000'
states=[9,8,8,8,8,8,8,8,8,8]
mom=[12,18,18,18,18,19,19,17,16,13]
def word(m,pre):
    assert m>=10 and m%6==4 and pre.startswith('1') and len(pre)<=m-9
    rows=[base[j*10:j*10+10] for j in range(6)]
    cols=['100100' if w=='1' else '011000' for w in pre[1:].ljust(m-10,'1')]
    return ''.join(row[0]+''.join(c[j] for c in cols)+row[1:] for j,row in enumerate(rows))+'0'
def check(m,pre):
    w=word(m,pre)
    n=len(w)
    assert n==6*m+1 and w.startswith(pre)
    s=states[:1]+[8]*(m-10)+states[1:]
    t=mom[:1]+[18]*(m-10)+mom[1:]
    for j in range(m):
        v=[1+int(b) for b in w[j::m]]
        assert sum(v)==3*s[j]-2*s[(j+1)%m]
        assert sum(i*b for i,b in enumerate(v))==3*t[j]-2*t[(j+1)%m]+3*s[0]*(j==0)
    F=0
    score=0
    for i,b in enumerate(w):
        assert score>=0
        score+=3*int(b)-1
        F=3*F+((1+int(b))<<i)
    assert score==-1
    g=3**m-2**m
    assert F%(g*g)==0 and gcd(g,42)==1
    M=1<<n
    h=(-F//(g*g)*pow(3**n,-1,M))%M
    h+=M*(((-pow(g*g,-1,7)-h)*pow(M,-1,7))%7)
    for j in [0,1,2,n]:
        y=g*g*(h+7*M*j)
        d=y+1
        assert d%14==7 and y%4==2
        for b in w:
            assert d%2==int(b)
            d=(3*d+int(b))//2
        assert (d-1)%(g*g)==0 and (d-1)*M==3**n*y+F
for m in (10,16,22,34,64,130,256,514,1024):
    x=7
    bits=''
    for _ in range(m-9):
        bits+=str(x%2)
        x=(3*x+x%2)//2
    check(m,bits)
    check(m,'1'*(m-9))
    check(m,('110000'*m)[:m-9])
    print(m,6*m+1,'passed')
# Every possible length-9 surviving prefix beginning 11 at the stated scale.
from itertools import product
count=0
for tail in product('01', repeat=7):
    pre='11'+''.join(tail)
    if all(3*pre[:i].count('1')>=i for i in range(10)):
        assert len(pre)<=.024*(6*64+1)
        check(64,pre)
        count+=1
print(count,'admissible length-nine prefixes')
