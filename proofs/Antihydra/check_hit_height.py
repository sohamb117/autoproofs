"""Exact comparisons for HitHeight.md and example ranks on the seed orbit."""
from fractions import Fraction as Q

k0 = 52000
assert (64*k0)**1000 < 2**k0
assert 3**125 > 2**198 and 3**200 < 2**317
for x in (0,2):
    assert 3000-1000*x >= 1750-585*x
    assert Q(4755*60,1000)+280+585*x <= 1750
    assert Q(4755*(366-124*x),1000)+5+585*x <= 1750
assert Q(60,1000)*(Q(28,100)-Q(1,k0))/(Q(280+3170+1,1000))>Q(48,10000)

def test(k):
    # With a fixed prefix, check the recurrence for all complete gaps.
    y=7
    s=[]
    n=0
    while len(s)<k:
        if y%2:
            j=len(s)
            c=Q(3,2)**(3*j-n)
            z=3*y*c
            if j:
                assert 8*z==27*(last_z+last_c)
            else:
                assert z==21
            s.append(n)
            last_z,last_c=z,c
        y=(3*y+1)//2
        n+=1
    p=1000000007
    d=6*k//100
    digits=[pow(2*pow(3,-1,p),i,p) for i in s]
    pivots={}
    for i in range(d,k):
        row=digits[i-d:i+1]
        for j in range(d+1):
            if row[j]==0: continue
            if j in pivots:
                mult=row[j]
                row=[(a-mult*b)%p for a,b in zip(row,pivots[j])]
            else:
                inv=pow(row[j],-1,p)
                pivots[j]=[(inv*a)%p for a in row]
                break
        if len(pivots)==d+1: break
    print(k,d+1,len(pivots))
    assert len(pivots)*10000>48*k

if __name__=='__main__':
    print("Rational bounds passed. Sample hit count, columns, rank modulo 1000000007")
    for k in (300,600,1200):
        test(k)

assert Q(421,1000)+Q(3,10)*Q(1585,1000)<Q(9,10)
assert Q(521,1000)<Q(9,10)*Q(584,1000)
assert Q(1,10)*(Q(42,100)-Q(1,k0))/Q(3591,1000)>Q(116,10000)
