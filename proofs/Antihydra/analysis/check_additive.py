"""Small exhaustive checks of the additive first-hit estimate."""
from fractions import Fraction as F
from math import pi,cos,comb,gcd,log
from cmath import exp
from itertools import combinations

def roots(s,J,u):
    """Centered odd residues t_s at additive conductor 2^J."""
    q=2**s
    return (u*pow(3,s-J-2,q)+q//2)%q-q//2

def check_vectors():
    count=0
    for J in range(8,111):
        for u in (1,3,7,17,2**J-1, 39103267):
            for s in (2,3,5,7,10,20):
                if 4*s>J: continue
                T=3*s
                ts=[roots(i,J,u) for i in range(s,4*s+1)]
                coords=[ts[-1]]
                for i,(x,y) in enumerate(zip(ts,ts[1:])):
                    q=2**(i+s)
                    e,r=divmod(y-3*x,q)
                    assert r==0 and abs(e)<=2
                    if e:
                        assert max(F(abs(x),q),F(abs(y),2*q))>=F(1,5)
                        coords.append(-e*q*3**(T-i-1))
                assert sum(coords)==3**T*ts[0]
                if len(coords)<=10:
                    for k in range(1,len(coords)+1):
                        assert all(map(sum,combinations(coords,k)))
                count+=1
    return count

def tree(m,h):
    if m==0:
        if not h: yield ()
        return
    if h<=0 or h>m: return
    for w in (0,1):
        for tail in tree(m-1,h+3*w-1):
            yield (w,)+tail

def check_swaps():
    pairs=terms=0
    for m in range(4,16):
        for h in range(1,m-2):
            if (m-h)%3: continue
            k=(m-h)//3
            words=list(tree(m,h))
            assert m*len(words)==h*comb(m,k)
            q=2**m
            coeff=[-2**i*pow(3,-1-i,q)%q for i in range(m)]
            residues=[sum(a*b for a,b in zip(w,coeff))%q for w in words]
            assert len(set(residues))==len(words)
            p=k/m
            for u in (1,3,7,13,63,113):
                for J in range(2,m+1):
                    freq=u*2**(m-J)
                    phases=[exp(2j*pi*(freq*r%q)/q) for r in residues]
                    selected=[]
                    for i in range(J-1):
                        if selected and selected[-1]==i-1: continue
                        z=roots(J-i,J,u)
                        assert ((coeff[i+1]-coeff[i])*u - (z<<i))%2**J==0
                        if abs(z)*5>=2**(J-i):
                            selected.append(i)
                    blocks={}
                    for w,v in zip(words,phases):
                        key=list(w)
                        for i in selected:
                            key[i:i+2]=sorted(w[i:i+2])
                        key=tuple(key)
                        blocks[key]=blocks.get(key,0)+v
                    mass=p**k*(1-p)**(m-k)
                    bound=(1-2*p*(1-p)*(1-cos(pi/5)))**len(selected)
                    assert abs(sum(phases))*mass<=bound+1e-10
                    assert sum(map(abs,blocks.values()))*mass<=bound+1e-10
                    pairs+=1
                    terms+=len(words)
    return pairs,terms

b=F(1585,1000)
assert 3**1000<2**1585 and 3**1000>2**1584
assert F(4,3)-F(1584,1000)+b/8+F(1,40)<-F(1,50)
c=1/log(4)/log(4*9**9/8**8)
print('phase vectors',check_vectors())
print('swap cases, terms',check_swaps())
print('constants',c, c/4*2*(1/9)*(8/9)*(1-cos(pi/5)))

def first_failure(d,N):
    height=1
    for i in range(1,N+1):
        height+=3*(d&1)-1
        if height==0: return i
        d+=(d+1)//2
    return None

def check_twists(N,L):
    d,h=7,1
    for _ in range(L):
        h+=3*(d&1)-1
        assert h>0
        d+=(d+1)//2
    m=N-L
    Q=2**m
    inv=pow(7*3**L,-1,Q)
    coeff=[-2**i*pow(3,-1-i,Q)%Q for i in range(m)]
    zplus={((sum(a*b for a,b in zip(w,coeff))-d)*inv)%Q for w in tree(m,h)}
    zminus={(z+Q//2)%Q for z in zplus}
    assert zplus.isdisjoint(zminus)
    for z in range(Q):
        D=7*(1+2**L*z)
        assert (z in zplus)==(first_failure(D,N)==N)
        assert (z in zminus)==(first_failure(D+2**(N-1),N)==N)
    return N,L,len(zplus),min(zplus),min(zminus)
for N,L in [(16,4),(19,4),(22,5)]:
    print('N,L, count each sign, least z+, least z-',check_twists(N,L))
