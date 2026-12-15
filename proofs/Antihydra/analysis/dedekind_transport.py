"""Dedekind reciprocity on the actual height cone, with n_i=2y_i+1.
This tests an upper consequence of the corridor, not an unproved lower estimate.
"""
from math import gcd
from fractions import Fraction as Q
from weighted_energy import orbit

def S(a,b):
    # 12 times the classical Dedekind sum, using reciprocity. The difference
    # S(a,b)-(a+inverse(a,b))/b is integral. Use Euclidean quotients.
    assert b>0 and gcd(a,b)==1
    a%=b
    if not a:return Q()
    den=b
    frac=Q(a+pow(a,-1,b),b)
    sign=1;v=0
    while a:
        q,r=divmod(b,a)
        v+=sign*q
        a,b=r,a
        sign*=-1
    return v+frac-(3 if sign<0 else 1)
def saw(x,b):
    t=x%b
    return 2*t-b if t else 0
def definition(a,b):
    return Q(3*sum(saw(x,b)*saw(x*a,b) for x in range(1,b)),b*b)

def data(a,F):
    Y,K=orbit(a,F)
    n=[2*y+1 for y in Y]
    r=[pow(3,j,v)*pow(2,-j,v)%v for j,v in enumerate(n)]
    if a==8:
        assert n[0]==15 and r[0]==1 and all(14*3**i<((v)<<i)<16*3**i for i,v in enumerate(n))
    else:
        assert n[0]!=15 and not 14*3**F<(n[F]<<F)<16*3**F
    assert min(3*k-i for i,k in enumerate(K[:-1]))>=0
    fail=3*K[-1]-F==-1
    if fail: assert all(3*(K[F]-q)<F-j for j,q in enumerate(K[:-1]))
    # k = sign * (n r_next - m r_now) mod nm, lifted to [3,nm+2].
    # The two required residues are 2k = r_now mod n, 3k = r_next mod m.
    sums=[S(c,b) for c,b in zip(r,n)]
    B=[];R=[]
    for i,(v,w) in enumerate(zip(n,n[1:])):
        e=3*v-2*w
        assert e==1-2*(Y[i]&1) and gcd(v,w)==gcd(w,6)==1
        k=(e*(v*r[i+1]-w*r[i])-3)%(v*w)+3
        assert gcd(k,v*w)==1 and (2*k-r[i])%v==(3*k-r[i+1])%w==0
        g=S(e*w*pow(v,-1,k),k)
        p=Q(v*v+w*w+k*k,v*w*k)
        assert g==e*(p-3)+sums[i]-sums[i+1]
        B.append(g);R.append(e*p)
    # Floating output only. The reciprocity checks above are exact.
    print('a, F, signs, initial, final, transported plus final minus initial',
          a,F,F-2*K[-1],float(sums[0]),float(sums[-1]),
          sum(map(float,B))+float(sums[-1]-sums[0]))
    return n,r,B,R,sums
if __name__=='__main__':
    for x in range(2,100):
        for y in range(1,x):
            if gcd(x,y)==1:assert S(y,x)==definition(y,x)
    for a,f in [(6,4),(10,7),(30,10),(8,400)]:data(a,f)

def enclosure():
    # R(k)=k/(n m)+(n/m + m/n)/k is convex. For seed 8,
    # m/n in [22/15,23/15] and  n_i>14(3/2)^i.
    for x in [Q(22,15),Q(23,15)]:
        assert x+1/x<Q(11,5)
    assert Q(3,15*22)+Q(11,15)<1
    assert (2+Q(11,5))*Q(2,3*14**2)/(1-Q(4,9))<Q(13,500)
    # R <= 1 + (2+11/5)/(nm). At a first failure,
    # D_l=sum_{i=l}^{F-1} B_i + S(r_F,n_F) - S(r_l,n_l)
    # <= 5h-2d + (13/500) (4/9)^l < -(d+5)/3 + (13/500) (4/9)^l
    # where d=F-l, h=K_F-K_l with 3h<=d-1.
    v,r,B,R,Sr=data(8,400)
    assert Sr[0]==Q(182,15)
    d=sum(B,Q())+Sr[-1]-Sr[0]
    assert 48<d<49
    print('ordinary 400-step value in (48,49), failure would require below',
          float(-Q(405,3)+Q(13,500)))
if __name__=='__main__':enclosure()

def power_terms(j,v):
    # v = n_j. Three pairwise coprime denominators v, A=2^j, B=3^j.
    # S(B/A,v)+S(v/B,A)+S(A/v,B)=E-3 for j>=1.
    assert j>=1
    A=1<<j;D=3**j
    z=Q(A*v,D)
    E=1/z+z/(A*A)+Q(A*A,D*D)/z
    T=S(v*pow(D,-1,A),A)+S(A*pow(v,-1,D),D)
    assert T+S(D*pow(A,-1,v),v)==E-3
    return T,E

def powers_check():
    # For seed 8, j>=1, z in (14,16). At F>=4, E_F>1/16,
    # and for l>=1, E_F-E_l>=1/16 - 1/14 -16/4^l -(4/9)^l/14.
    # Consequently
    #  sum_{i=0}^{F-1} B_i - T_F
    #   < -F/3 + S(1,15) + 3 - 1/16 - 5/3 + 13/500.
    # At 4<=l<F, sum_{i=l}^{F-1} B_i - T_F + T_l < -(F-l)/3-1.59.
    c=Q(182,15)+3-Q(1,16)-Q(5,3)+Q(13,500)
    assert c<Q(13431,1000)
    c4=Q(13,500)*Q(4,9)**4+Q(1,14)-Q(1,16)+Q(16,4**4)+Q(4,9)**4/14-Q(5,3)
    assert c4<-Q(159,100)
    for a,f in [(6,4),(10,7),(30,10),(8,400)]:
        v,r,B,R,Sr=data(a,f)
        T,E=power_terms(f,v[-1])
        full=sum(B,Q())-T
        if a==8:
            assert full==sum(B,Q())+Sr[-1]+3-E and full>-Q(f,3)+c
            for l in (4,32,199,399):
                T0,E0=power_terms(l,v[l])
                assert sum(B[l:],Q())-T+T0==sum(B[l:],Q())+Sr[-1]-Sr[l]+E0-E
        else:
            assert Sr[0]!=Q(182,15)
            assert not 14<Q(v[f]<<f,3**f)<16
        print('powers',a,f,'B-T',float(full),'E',float(E))
if __name__=='__main__':powers_check()
