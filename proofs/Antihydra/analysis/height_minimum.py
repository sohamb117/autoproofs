"""A scalar minimization over a real seed interval. No unknown endpoint is an input.
The upper witness at a first failure would be (F-1)/3.
A uniform lower bound F/3 for the minimum at seed 8 remains to be proved.
"""
from fractions import Fraction as Q
from weighted_energy import orbit
beta=Q(3,2)
t=1/beta

def cap(i,F):
    # y_{i+1}+1 <= 8 beta^(i+1) for the exact seed.
    return min(F-i,4+(117*(i+1))//200)

def ramp(x):
    v=x%2
    if v<=t:return -v/2
    if v<=2-t:return v-1
    return 1-v/2

def cost(x):
    v=x%2
    return max(Q(),min(v,2-v)-t)

def components(x,F,a=8):
    z=F*(x-a+1)
    h=b=Q()
    # For controls retain the correct bit bound for the real upper height.
    for i in range(F):
        v=cost(x)
        m=min(F-i,1+(a-1).bit_length()+(117*(i+1))//200)
        h=max(h,v*beta**m)
        b=max(b,v)
        z+=(i+3-F)*ramp(x)
        x*=beta
    return z,b,h

def objective(x,F,a=8):
    z,b,h=components(x,F,a)
    return max(z+Q(3*F,2)*b,6*F*h)

def thresholds():
    assert beta**200<2**117
    # For m=cap(i,F), m <= F-i and 200*m <= 917+117*i.
    # Hence 317*m <= 917+117*F.
    assert 317*3>917 and 317*37>117*100
    # Affine part is constant on any interval with no violation:
    # sum_{i<F} (i+3-F)*beta^i = 2F by induction.
    assert 2*beta==3
    # If Hmax=max_i beta^m_i cost(x_i) < 1/6 and first cost>0 is
    # at i, the lost endpoint z is beta^(-i) cost(x_i) away. At time
    # i+1 its image is an integer q = y_{i+1} or y_{i+1}+1. With
    # s=i+1+v2(q), its image is odd at s and even from i+1 to s-1.
    # If s<F, beta^s |x-z|<1/6 forces cost(x_s)>1/6. Hence s>=F,
    # z belongs to I_F, and all later constraints are satisfied along
    # the segment [x,z]. There the affine part changes by at most
    # 3/2 |i+3-F| cost(x_i) <= 3F/2 max cost(x_j) for F>=2.
    assert Q(1,3)-Q(1,6)==Q(1,6)

def exact_minimum(a,F):
    # Enumerate all affine pieces of the elementary waves. On each
    # cell the objective is the max of affine functions. Its minimum
    # can be checked by line intersections, including exact corners.
    left,right=Q(a-1),Q(a)
    points={left,right}
    for i in range(F):
        u=beta**i
        for k in range(int(left*u/2),int(right*u/2)+1):
            for d in (0,t,1,2-t):
                x=(2*k+d)/u
                if left<x<right:points.add(x)
    def lines(x):
        z,_,_=components(x,F,a)
        vec=[z,Q()]
        for i in range(F):
            h=min(F-i,1+(a-1).bit_length()+117*(i+1)//200)
            b=cost(x*beta**i)
            vec+=[z+Q(3*F,2)*b,6*F*b*beta**h]
        return vec
    p=sorted(points)
    l=lines(p[0]);m=max(l)
    for b in p[1:]:
        r=lines(b)
        m=min(m,max(r))
        # A cell with an affine lower bound >=m cannot improve the best.
        if max(map(min,l,r))<m:
            for i,x in enumerate(l):
                for j in range(i):
                    if (x-l[j])*(r[i]-r[j])<0:
                        w=(x-l[j])/(x-l[j]+r[j]-r[i])
                        m=min(m,max((1-w)*u+w*v for u,v in zip(l,r)))
        l=r
    return m,len(p)-1

def example(a,F):
    y,k=orbit(a,F)
    H=y[F]
    lo=H*t**F;hi=(H+1)*t**F
    assert H<<F==(a-1)*3**F+sum(((q%2)<<i)*3**(F-i-1) for i,q in enumerate(y[:-1]))
    assert all(3*k[i]>=i for i in range(F))
    assert all(a-1<=x<=a and components(x,F,a)==(k[F],0,0) for x in [lo,hi,(lo+hi)/2])
    if a==8:
        assert 39*t**4<=lo<hi<=40*t**4 and y[0]==7
        if F==400:assert k[F]==211 and 3*k[F]>F
    else:
        assert (a,F,H,''.join(str(x%2) for x in y[:-1])) in [
            (6,4,27,'1000'),(10,7,162,'1010000'),(30,10,1701,'1001100000')]
        assert hi<39*t**4 or lo>40*t**4
        assert 3*k[F]+1==F
    if F<=13:
        m,size=exact_minimum(a,F)
        assert m==k[F]
        print(a,F,'affine cells',size,'global min',m,'3 min - F',3*m-F)
    else:print(a,F,'height interval minimizer value',k[F],'3 min - F',3*k[F]-F)

if __name__=='__main__':
    thresholds()
    for x in [(6,4),(10,7),(30,10),(8,4),(8,7),(8,10),(8,13),(8,400)]:
        example(*x)

def signed_bounds(x,F,a=8):
    z,b,h=components(x,F,a)
    radius=Q(3*F,2)*b
    return min(z-radius,F-6*F*h),max(z+radius,6*F*h)

def contact(x,F):
    return sum(t**i*cost(x*beta**i) for i in range(F))
def geometry(a,F):
    # For x in [a-1,a], let J=sum t^i d(beta^i x). Then
    # dist(x,I_F)/4 <= J <= 4 dist(x,I_F).
    # Lower: at the first violation i, let z be the lost endpoint and
    # delta=|z-x|. The contribution at i equals delta. At the first s>i
    # with beta^s z odd, add at least t^s/3-delta (when s<F).
    # Until then z is preserved and dist(x,I_F)<=delta+t^s.
    # If s>=F, z is in I_F. Upper: put eps=dist(x,I_F).
    # For beta^j eps<1/3 there can be at most one violating index i<=j:
    # z lies between x and the closest survivor. If s<=j, any survivor
    # is at distance >= t^s/3 from z, contradicting the choice of j.
    # At i<k<=j the image of z is even, which makes these scales good.
    # For beta^k eps>=1/3 the geometric tail contributes <=3 eps.
    # All statements pass to the nested limit since J has tail <= t^F.
    Y,K=orbit(a,F)
    l=Y[-1]*t**F;h=l+t**F
    points={Q(a-1),Q(a),l,h}
    for i in range(F):
        for k in range(int((a-1)*beta**i/2),int(a*beta**i/2)+1):
            for u in (0,t,1,2-t):
                x=(2*k+u)*t**i
                if a-1<x<a:points.add(x)
    # The distance and J are affine between these knots, so tests
    # of the inequalities at knots certify them on the entire interval.
    for x in sorted(points):
        eps=max(0,l-x,x-h)
        assert eps/4<=contact(x,F)<=4*eps
    for x in (l,(l+h)/2,h):
        assert signed_bounds(x,F,a)==(K[F],K[F])
    print('distance inequalities on',len(points)-1,'pieces, seed',a,'length',F)

if __name__=='__main__':
    for a,n in [(6,4),(10,7),(30,10),(8,13)]:geometry(a,n)
