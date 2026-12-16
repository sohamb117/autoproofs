from fractions import Fraction as F
from math import log
def trajectory(d,n):
    bits=[]
    for i in range(n):
        bits.append(d%2)
        d=(3*d+1)//2
    return bits
def delta(d,j):
    h=1;v=F(1)
    for i,u in enumerate(trajectory(d,j)):
        if not h:return 0
        if i==j-1:return v*(1-2*u)/3
        v*=F(4-2*u,3)
        h+=3*u-1
def inv(bits):
    d=0
    for i,w in reversed(list(enumerate(bits))):
        d=(2*d-w)*pow(3,-1,2**len(bits))%2**len(bits)
    return d
assert trajectory(21,7)==[1,0,0,0,0,0,1]
for n in (4,10,640,1000):
    a=-pow(21,-1,2**n)%2**n
    assert trajectory(7*a,n)==[1]+[0]*(n-1)
    k=(n-1)//3
    word=[1]*k+[0]*(2*k+1)
    a=inv(word)*pow(7,-1,2**n)%2**n
    assert trajectory(7*a,n)==word
    assert all(1+3*sum(word[:j])-j>0 for j in range(n))
    assert 1+3*sum(word)-n==0
for j in range(2,15):
    vals=[delta(d,j) for d in range(1,1<<j,2)]
    assert all(x==-y for x,y in zip(vals,vals[len(vals)//2:]))
    assert (sum(v*v for v in vals)/len(vals))**3<=F(2,27)**3*F(32,27)**(j-1)
print('Adversarial multipliers and 13 exact stopped difference levels passed')
