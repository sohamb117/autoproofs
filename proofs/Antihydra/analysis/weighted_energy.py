from fractions import Fraction as Q
from itertools import accumulate
def orbit(a,F):
    y=a-1
    Y=[y];K=[0]
    for i in range(F):
        K.append(K[-1]+(y&1))
        y=(3*y+(y&1))>>1
        Y.append(y)
    return Y,K

def check(a,F):
    Y,K=orbit(a,F)
    E=[Q(Y[-1]<<j,3**j)-Y[-j-1] for j in range(F+1)][::-1]
    assert all(0<=v<1 for v in E)
    for i,(x,y) in enumerate(zip(E,E[1:])):
        assert 3*x-2*y==(Y[i]&1)
        assert abs(x-y)<=Q(1,3)
    for w in ([1]*F, list(range(1,F+1)),[3**i for i in range(F)]):
        energy=sum((3*w[i]-(2*w[i-1] if i else 0))*E[i]**2+6*w[i]*(E[i]-E[i+1])**2 for i in range(F))
        assert energy==sum(w[i]*(y&1) for i,y in enumerate(Y[:-1]))
        if 3*K[-1]==F-1:
            assert all(3*K[i]>=i for i in range(F))
            assert 3*energy<=sum(w)-w[-1]
    print(a,F,K[-1],float(sum(x*x for x in E)),float(6*sum((x-y)**2 for x,y in zip(E,E[1:]))),float(2*E[0]**2))
if __name__=='__main__':
    for a,n in ((6,4),(10,7),(30,10),(8,40),(8,400)):check(a,n)
