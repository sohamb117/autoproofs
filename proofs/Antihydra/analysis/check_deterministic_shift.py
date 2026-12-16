"""Finite tests for the single-shift squareclass and rank claims."""
from itertools import combinations
from math import prod,isqrt
from check_window_rank import insert


def orbit(n):
    B=6*(n+10)**2
    Z=7*(1<<B)*3**n
    d=7
    D=7*(1+(1<<B))
    values=[D]
    V={7*3**n,8*3**n}
    k=0
    for i in range(n):
        w=d%2
        assert D%2==w
        k+=w
        f=(3*D+1)//2
        d=(3*d+1)//2
        assert f==d+7*3**(i+1)*(1<<(B-i-1))
        for j in (0,1):
            y=3**(n-i)*(1<<i)*(D+j)
            z=3**(n-i-1)*(1<<(i+1))*(f+j)
            assert y*z==6*(D+j)*(f+j)*(3**(n-1-i)*(1<<i))**2
            assert (y==z)==(w==j)
            V.add(z-Z)
        D=f
        values.append(D)
        assert 3*k>=i+1
    assert len(V)==n+2 and min(V)>0 and max(V)<=8*3**n
    return Z,V,values

def allsubsets(n):
    Z,V,values=orbit(n)
    count=0
    for m in range(1,len(V)//2+1):
        assert Z>4*16**m*(m+2)*(4*m*max(V))**(2*m)
        for S in combinations(V,2*m):
            value=prod(Z+a for a in S)
            assert isqrt(value)**2!=value
            count+=1
    print('direct nonsquare checks',count)

def certificate(n):
    B=6*(n+10)**2
    # Construct only residues of the very large shift at each prime.
    from check_window_rank import primes
    d=7
    bits=[]
    for i in range(n):
        bits.append(d%2)
        d=(3*d+1)//2
    cols=[[0,0] for _ in range(n)]
    rows=0
    for p in primes(10**6):
        x=7*(1+pow(2,B,p))%p
        t=(p-1)//2
        inv=(p+1)//2
        signs=[]
        for w in bits+[0]:
            if x==0 or x==p-1:break
            signs.append([int(pow(x+j,t,p)==p-1) for j in (0,1)])
            x=(3*x+w)*inv%p
        else:
            twist=int(pow(6,t,p)==p-1)
            for i in range(n):
                for j in (0,1):
                    cols[i][j]|=(signs[i][j]^signs[i+1][j]^twist)<<rows
            rows+=1
            if rows==n+32:break
    assert rows==n+32
    joint,left,right={},{},{}
    odd=0
    for i,(a,b) in enumerate(cols):
        odd+=bits[i]
        insert(left,a)
        insert(right,b)
        insert(joint,a)
        insert(joint,b)
        assert (len(joint),len(left),len(right))==(i+1,odd,i+1-odd)
    print(n,rows,p,len(joint),len(left),len(right))

if __name__=='__main__':
    allsubsets(8)
    d=7
    score=0
    for i in range(1000):
        score+=3*(d%2)-1
        assert score>=0
        d=(3*d+1)//2
    print('first 1000 survival checks passed')
    for n in [32,128,512,1024]:
        certificate(n)
