"""Exact local lattice check, fast with optional gmpy2."""
try:
    from gmpy2 import mpz
except ImportError:
    mpz=int
from fractions import Fraction as Q
def rectangle(m,z,h,V):
    P=mpz(1)<<z
    bound=2*mpz(3)**h
    a=pow(mpz(3),m,P)
    x,s=P,0
    y,t=a,1
    while y>=bound:
        k,u=divmod(x,y)
        x,s,y,t=y,t,u,s-k*t
    assert x>=bound>y>=0 and s*t<=0
    assert (x-a*s)%P==(y-a*t)%P==0
    assert abs(x*t-y*s)==P
    assert abs(t)>=mpz(1)<<V
    return int(abs(t).bit_length())-1-V

def checks():
    L=2**38;d=2**16
    r0=52000;r1=81264
    for r,h in [(r0,d//2),(r1,51200)]:
        for i in [0,d-h]:
            j=d-i-h
            print(r,i,h,rectangle(L+d-j,r+d-i,h,d-i+1),flush=True)

if __name__=='__main__':checks()

def logs(x):
    k=0
    while x<1:x*=2;k-=1
    while x>=2:x/=2;k+=1
    def series(z):
        y=(z-1)/(z+1)
        return 2*sum(y**(2*i+1)/(2*i+1) for i in range(18))
    err=Q(1,10**17)
    # Tail from exponent 37 is below 2*(1/3)^37/(37*(1-1/9)).
    return k+series(x)/(series(Q(2))+err), k+(series(x)+err)/series(Q(2))

def H(p):
    return -p*logs(p)[0]-(1-p)*logs(1-p)[0]
def lowH(p):
    return -p*logs(p)[1]-(1-p)*logs(1-p)[1]
def end(p):
    return p+(1-lowH(p))/logs((1-p)/p)[0]
def numeric():
    a=logs(Q(3,2))[1]
    d=65536;r=52000;R=81264
    x,p,t=Q('.475'),Q('.305'),Q('.068')
    assert d*H(x)<d-113
    assert r*H(p)<d-a*d/2-226
    assert r*H(p)+(R-r)*H(t)<d-a*(d-51200)-226
    assert x*d+r*p+(R-r)*t>Q(d+R,3)+46
    assert end(t)<Q(1,3)
    assert x*d+r*(p-end(p))>Q(d,3)
    assert x*d+r*p>Q(d+r,3)
    print('finite entropy tests passed')
    b=Q('1.58496250072')
    assert b<logs(Q(3))[0]<logs(Q(3))[1]<b+Q('0.00000000001')
    C={2:2-a}
    # upper bounds on 2^(-1/j)
    for j,upper in [(2,Q('.707106782')),(3,Q('.793700527'))]:
        assert 2*upper**j>1
        C[j+1]=j+1-j*logs(1+upper)[1]
    for global_case in (True,False):
        ps=list(map(Q, ['.3986','.3467','.21845','.0708'] if global_case else ['.3435','.309','.26885','.0708']))
        z=Q('1.416' if global_case else '1.365')
        y=[C[s]/s for s in [4,3,2]]
        if global_case:
            for j,s in enumerate([4,3]):
                y[j]=(1+(1-1/b)*C[s-1])/s
        y.append(1-a*(1-z/(1+a)))
        ends=[b/4,b/3,b/2,z]
        x=Q('.499999')
        assert H(x)<1-Q(1,10**18)
        total=x;prev=0;h=0
        for j,(u,p) in enumerate(zip(ends,ps)):
            total+=(u-prev)*p;h+=(u-prev)*H(p)
            assert y[j]-h>Q('.000020')
            prev=u
        assert total-(1+z)/3>Q('.00013')
        assert end(ps[-1])<Q(1,3)
        p=Q('.305')
        assert b/2*H(p)<y[2]-Q('.001')
        assert x+b/2*(p-end(p))>Q(1,3)
        assert x+b/2*p>(1+b/2)/3
        print('asymptotic endpoint',float(z+1),'score margin per 3d',float(total-(1+z)/3))

if __name__=='__main__':numeric()

def enumerate_small():
    from collections import defaultdict
    from itertools import product
    tested=0
    for f in range(4,11):
        for L in (0,3,11):
            for s in (2,3,4):
                blocks=[range(j*f//s,(j+1)*f//s) for j in range(s)]
                r=max(len(B) for B in blocks)*2+3
                fibers=defaultdict(list)
                for z in range(2**f):
                    x=1+3**L*z
                    bits=[]
                    for i in range(f):
                        bits.append(x&1)
                        x+=x//2
                    fibers[x%(1<<r)].append(bits)
                C=set()
                for group in fibers.values():
                    for x,y in product(group,repeat=2):
                        C.add(tuple(a-b for a,b in zip(x,y)))
                for B in blocks:
                    P={tuple(x for i,x in enumerate(c) if i not in B) for c in C}
                    if len(P)<len(C):break
                else:
                    mass=sum(Q(1,2**sum(t!=0 for t in c)) for c in C)
                    assert sum(len(g)**2 for g in fibers.values())<=mass*2**f
                    # Rational majorants for 2^(-1/(s-1)).
                    u=[0,0,Q(1,2),Q('.707106782'),Q('.793700527')][s]
                    assert mass**s<=(1+u)**((s-1)*f)
                    tested+=1
    print('small injective projection tests',tested)
    assert tested>25

if __name__=='__main__':enumerate_small()
