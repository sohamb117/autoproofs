"""Verify the two entropy inequalities of sparse_masks.md by integer intervals."""
from functools import lru_cache
S=10**10
@lru_cache(None)
def low(n):
    # Return floor(S log2 n) within 11 units by truncating binary digits.
    if n==0: return 0
    b=n.bit_length()-1
    x=n<<(128-b)
    t=b
    for _ in range(34):
        x=x*x>>128
        t*=2
        if x>=2<<128:
            t+=1
            x>>=1
    return t*S>>34

# For a,b>=0, return a lower bound on (a+b)H(a/(a+b)).
def split(a,b):
    return (a+b)*low(a+b)-a*low(a)-b*low(b)-11*(a+b)

def upper(counts):
    n=sum(counts)
    return n*(low(n)+11)-sum(c*low(c) for c in counts)

def check():
    m=10000
    d=218
    costs=[]
    for i in range(0,m,10):
        for z in range(d+1):
            t=d-z
            if t>i or z>m-i-10:continue
            choices=split(t,i-t)+split(z,m-i-10-z)
            if 57*choices<66250*S:continue
            # Maximum at the clamped critical frequency. Denominator 3m.
            f=max(3*i,min(3*(i+10),m-z+3*t))
            cost=upper([3*z,f-3*t,3*m-3*z-f+3*t])+3*upper([d,m-d])
            cost-=3*m*(low(3)-S)+f*S
            if 57*cost<=3*74000*S:
                costs.append((cost,i,z))
                break
        else:raise AssertionError(i)
    print(len(costs),'intervals verified',max(costs),'max cost',57*max(costs)[0]/(300*m*S))
    assert 9183*1000 < 9250*993
    # All log-over-length and polynomial times exponential losses
    # decrease thereafter. Bound log2(e*L) by 21 at the cutoff.
    from fractions import Fraction as Q
    L=2**19
    assert 1+4*21<Q(".00017")*L
    assert 2+3*21<Q(".0002")*L
    assert Q(".00004")*L>Q("20.9")
    assert 2**9>Q("1.86")**10
    assert Q(2,2**20)/Q("1.86")+Q(1,10**10)<Q(".0000011")
    assert Q(".0008")*L>419
    assert 144*L**3*10**100<2**419
    assert 144*Q(".0000011")+Q(".000001")<Q(".0002")
    assert 1-Q(".00585")-Q(".000202")-Q(".993")>Q(".000901")
    assert Q(".583")*Q("1.585")<Q(".925")
    assert Q("1.6")*Q(".5849")>Q(".925")+Q(2,L)
    assert 3**10000>2**15849 and 3**10000<2**15850
    assert 3**1000000<2**1584966
    print("cutoff margins passed")
if __name__=='__main__':check()
