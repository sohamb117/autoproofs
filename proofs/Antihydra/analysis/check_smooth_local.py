"""Elementary checks only. The asymptotic character estimate is separate."""
from itertools import product
from fractions import Fraction as Q
def masks():
    values={0:()}
    for d in range(1,11):
        m=3**d
        values={2*x+i*(m//3):(i,)+w for x,w in values.items() for i in range(4)}
        if d>=2:
            L=m-7*2**(d-2)
            U=3*(m-2**d)-L
            assert U-L==m+2**(d-1)
            assert all(v in values for v in range(L,U+1))
        for x,w in values.items():
            assert sum(y*2**i*3**(d-i-1) for i,y in enumerate(w))==x
    print("verified ternary intervals through length 10")

def test():
    d=3
    m=3**d
    for n in range(10,16):
        x=7
        bits=[]
        for i in range(n):
            bits.append(x%2)
            x=(3*x+x%2)//2
        J=max(i for i in range(n) if bits[i])
        q=(J+d)//d
        first=J+1-(q-1)*d
        starts=[0]+[first+d*i for i in range(q-1)]
        H=2**n*(x//3**(n-1-J))
        C=[sum((3+bits[i])*2**(i-s)*3**(s+h-1-i) for i in range(s,s+h))
           for s,h in zip(starts,[first]+[d]*(q-1))]
        C[0]+=4*3**first
        C[-1]+=3*2**d
        for tup in product((34,37,40),repeat=q-2):
            T=(0,)+tup+(33,)
            groups=[2**s*((C[j]-T[j])*3**(J-s-h+1)+(2**h*T[j+1]*3**(J-s-h+1-d) if j<q-1 else 0))
                    for j,(s,h) in enumerate(zip(starts,[first]+[d]*(q-1)))]
            assert sum(groups)==H and min(groups)>0 and 2*groups[0]>H
            def ord3(t):
                r=0
                while t%3==0:r+=1;t//=3
                return r
            vals=list(map(ord3,groups))
            assert all(a>b for a,b in zip(vals,vals[1:]))
    print("seed identities and valuations passed")
    assert Q(54,10)*Q('1.5849')>Q('8.55')
    assert Q(54,10)*Q('1.585')*2<18
    assert 3**10000>2**15849 and 3**10000<2**15850
    assert Q('8.55')*Q('.98')>Q('8.3')
    assert Q('.60')/Q('5.4')>Q('.11')
    assert Q('1')/Q('5.4')<Q('.186')
    print('exponents passed')

if __name__=='__main__':
    masks()
    test()
