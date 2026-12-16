"""Exact numerical margins, degree search, and elementary orbit identities."""
from fractions import Fraction as F
from math import comb, gcd

def v(x,p):
    if not x: raise ValueError
    a,b=x.numerator,x.denominator
    k=0
    while a%p==0:a//=p;k+=1
    while b%p==0:b//=p;k-=1
    return k

def degrees():
    low,high=F(15849,10000),F(15850,10000)
    assert 2**15849<3**10000<2**15850
    candidates=[]
    positive=[]
    for H in range(2,11):
        for s in range(2,H+1):
            for m in range(1,H-s+2):
                def margin(b):
                    return (s-1)*(1-b*m/H)+(b-1)*(1-F(2,H))
                bound=min(margin(low),margin(high))
                if bound>0:
                    assert bound>F(1,25)
                    positive.append((bound,H,s,m))
                else:
                    assert max(margin(low),margin(high))<0
                    candidates.append((H,s,m))
    assert candidates==[(9,3,7),(10,3,8)]
    print('positive margins',len(positive),'minimum lower bound',min(positive))
    for H,s,m in candidates:
        # g'=c*t^(m-2)*(t-1)^2
        raw=[F(1,m-1),F(-2,m),F(1,m+1)]
        c=[x/sum(raw) for x in raw]
        coeff=[F(0)]*(m-1)+c
        shifted=[sum(x*comb(i,k) for i,x in enumerate(coeff) if i>=k) for k in range(H)]
        assert shifted[:3]==[1,0,0] and shifted[3]>0
        unit=c[-1]*F(2,3)**v(c[-1],3)
        print('H',H,'coefficients',list(map(int,c)),'unit',unit)
        assert unit==(14 if H==9 else 28)

def orbit(seed,n):
    d=[seed]
    for _ in range(n):d.append((3*d[-1]+1)//2)
    A=F(2,3)
    U=[A**i*x for i,x in enumerate(d)]
    L=[max([0]+[k+1 for k in range(i) if d[k]%2]) for i in range(n+1)]
    count=0
    for l in range(1,n+1):
        S=2*seed*F(3,2)**l+sum((d[l-1-r]%2)*F(3,2)**r for r in range(l))
        assert S==2*d[l]
        if d[l-1]%2:assert (2*d[l])%3==1
    for i in range(1,n):
        for j in range(i+1,n):
            if d[i]%2*d[j]%2==0:continue
            x,y=U[i],U[j]
            t=y/x
            p,q=t.numerator,t.denominator
            gap=j-i
            D=L[j]-L[i]
            assert v(t,2)==gap and v(t,3)==-D
            B=q//3**D
            assert B%3 and B%2 and q==B*3**D
            assert x.numerator%B==0
            if seed==7:assert A**i/24<=t-1<=A**i/7
            # Exact product of the three pairs of linear forms
            product=F(p*(p-q),2**gap*3**D)
            assert product==F(p//2**gap)*B*(t-1)
            assert gcd(p-q,q)==1
            count+=1
    return count
if __name__=='__main__':
    degrees()
    print('orbit pairs',sum(orbit(s,100) for s in (7,21,105,315)))

def poles():
    # Force denominator poles, including the exceptional leading prime 7.
    count=0
    for p in (5,7,11,13,17,19):
        for e in range(1,9):
            for r in (1,2,3,4):
                t=F(r,p**e)
                f=t**8*(36-63*t+28*t*t)
                assert v(f,p)==v(F(28),p)-10*e
                count+=1
    b=F(15850,10000)
    assert F(9,20)*(10-6*b)>F(22,100)
    assert b*F(15,100)+20*F(12,1000)<10-6*b
    return count

if __name__=='__main__':
    print('degree-ten pole tests',poles())
