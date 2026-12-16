"""Rational certificates and small gap-projection examples for sliding.md."""
from fractions import Fraction as F
from collections import defaultdict
from check_projection import logs,H,end

B=F('1.58496250072')
assert B<logs(F(3))[0]<logs(F(3))[1]<B+F(1,10**11)
def collision(q):
    # Upper bound 2^(-q/(1-q)) by using log enclosures on a dyadic grid.
    assert 0<q<1
    l,r=0,10**11
    while l+1<r:
        a=(l+r)//2
        if logs(F(a,10**11))[0]>=-q/(1-q): r=a
        else:l=a
    return 1-(1-q)*logs(1+F(r,10**11))[1]

def certify(enhanced):
    if enhanced:
        times=[50*i for i in range(1,14)]+[900,950,1000,1100,1250,1350,1500,1600,1755]
        starts=[-1]*13+[0,0,0,50,150,200,300,350,450]
        probs=[41593,41281,40912,40470,39936,39283,38471,37446,36125,34385,
               32027,28737,24042,19764,19307,17378,15448,15237,15221,15041,14864,14555]
    else:
        times=[50*i for i in range(1,22)]+[1200,1300,1450,1550,1600,1644]
        starts=[0]*21+[100,150,250,300,350,350]
        probs=[36229,35771,35283,34762,34204,33606,32964,32273,31527,30721,
               29848,28899,27867,26742,25512,24166,22691,21076,19307,17378,
               15286,14402,14222,14090,13808,13709,13400]
    total=F('0.499999')
    assert H(total)<1-F(1,10**18)
    prev=0
    floor={0:F(0)}
    target=0
    last=F(1,2)
    slack=[]
    count=[]
    eps=F(1,10**9)
    assert len(times)==len(starts)==len(probs)
    for i,j,p in zip(times,starts,probs):
        x=F(i,1000)
        if j==-1:
            q=x/(B+F(1,10**11))-eps
            floor[i]=q+(1-1/B)*(1-q)*collision(q/(1-q))-F(3,10**7)
        else:
            q=x/(B+F(1,10**11))-F(j,1000)-eps
            floor[i]=floor[j]+collision(q)-eps
        y=F(p,100000)
        assert 0<y<last
        last=y
        target+=(x-prev)*H(y)
        total+=(x-prev)*y
        slack.append(floor[i]-target)
        count.extend([total-(1+x)/3,total-(x-prev)*end(y)-(1+prev)/3])
        prev=x
    print(float(1+prev),'entropy and count slack',float(min(slack)),float(min(count)))
    assert min(slack)>F(1,10**6) and min(count)>F(1,5000)
    w=F(4,10**9)
    assert w*w*2*F('.0314')>F(1,10**18)
    assert H(w)+w<F(2,10**7)

def examples():
    tests=wrap=nontriv=tried=0
    for d in range(4,10):
        for a in [1,7,21,7*3**9]:
            for s in range(1,4):
                for r in (d//2,d,d+2):
                    groups=defaultdict(list)
                    for z in range(2**d):
                        x=7+a*z
                        bits=[]
                        for i in range(d+s):
                            if i<d: bits.append(x%2)
                            x=(3*x+1)//2
                        groups[x%2**r].append(bits)
                    C={tuple(i-j for i,j in zip(b,c)) for g in groups.values() for b in g for c in g}
                    for h in range(1,d):
                        if 3**(s+h)>=2**(r+s):continue
                        tried+=1
                        for j in range(d):
                            P={tuple(c[(j+i)%d] for i in range(h,d)) for c in C}
                            if len(P)<len(C):break
                        else:
                            tests+=1
                            wrap+=h>=2
                            nontriv+=h>=2 and len(C)>1
    print("finite projection families tried, passed, wrapping, nontrivial wrapping:",tried,tests,wrap,nontriv)
    assert nontriv
if __name__=='__main__':
    certify(False)
    certify(True)
    examples()
