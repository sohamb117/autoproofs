"""Exact interval unions, independent of the proof by first exit."""
from fractions import Fraction as Q
a=Q(2,3)
delta=Q(1,6)

def depth(m):
    return (m&-m).bit_length()-1

def test(d,n,left=-delta,right=delta):
    U=[(Q(d),Q(d+1))]
    power=Q(1)
    x=d
    cost=0
    for i in range(n):
        m=3*x//2+1
        cost+=min(1+depth(m),n-i)
        V=[]
        for l,r in U:
            for j in range(int(l/power)//2-1,int(r/power)//2+2):
                rl=2*j-a+left*a**min(n-i,1+depth(3*j-1))
                rr=2*j+a+right*a**min(n-i,1+depth(3*j+1))
                p=max(l,power*rl)
                q=min(r,power*rr)
                if q>=p:V.append((p,q))
        U=V
        x=(3*x+1)//2
        power*=a
    assert U==[(Q(d) if power*x==d else power*(x+left),Q(d+1) if power*(x+1)==d+1 else power*(x+1+right))],(U,x)
    first=d
    run=0
    while run<n and first%2==d%2:
        run+=1
        first=(3*first+1)//2
    assert cost==2*n-run
    return cost

if __name__=='__main__':
    for n in range(1,11):
        for l,r in [(-delta,delta),(delta,delta),(-delta,-delta),(delta,-delta),(Q(1,13),-Q(1,11))]:
            v=[test(d,n,l,r) for d in range(1,2**n+1)]
        assert max(v)==2*n-1
    print('complete words checked',2**11-2)
    for n in [20,50,100,200,500]:
        print(n,test(7,n))
