"""Rational bounds for one unshifted lcm. No floating point or factorization."""
from fractions import Fraction as F
from math import lcm,prod
from itertools import product
b=F(1585,1000)
a=F(5849,10000)
assert 2**1585>3**1000 and 3**10000>2**15849
# N>=10^6, h=floor(sqrt(N)/2), compare in units of h*N.
main=(F(9,25)-F(1,3))*a*F(1999,2000)
over=b/F(10**6)+(F(585,1000)/2000+F(1,5)/10**6)/3
loss=b*(F(9,25)+F(2,500))**2/16
assert main-loss-over>F(2,1000)
# moving-form correction with K=2000 and h>=2000.
extra=F(123,100)*F(2,2000)*F(586,1000)+F(5,10000)
assert extra<F(15,10000)
# h<=2.25 N^(1/3), u=N^(1/3)>=100. Divide by N.
h=F(9,4)
left=a*(1-h/100**2)
right=b*h/100**2+ h/3*(F(585,1000)*h/100+F(1,5)/100**2)+b*h*(h/3+F(2,100))**2/4
assert left>right
print('square-root margin',float(main-loss-over),'abc extra',float(extra),'cube-root margin',float(left-right))
count=0
for length in range(1,14):
    for w in product(range(2),repeat=length):
        D=0
        for i,v in enumerate(w):
            D=3*D+2**i*v
        x=2**length+(-D*pow(3**length,-1,2**length))%2**length
        d=[x]
        for v in w:
            assert d[-1]%2==v
            d.append((3*d[-1]+v)//2)
        L=lcm(*d)
        assert L<=3**length*x*d[-1]**sum(w)
        J=[0]+[i+1 for i,v in enumerate(w) if v]
        K=sum(j-i for i in J for j in J if j>i)
        assert 4*K<=length*len(J)**2
        assert L*3**K>=prod(d[i] for i in J)
        count+=1
print('word checks',count)
p=F(9,25)
q=F(481,500)
assert (1/(2*p))**9*(1/(2*(1-p)))**16<q**25
H=5792
assert 4*H**2<=2**27<4*(H+1)**2
tail=8*q**H*((H+1)/(1-q)+q/(1-q)**2)
assert tail<2**-300
print('tail bound in log2:',tail.numerator.bit_length()-tail.denominator.bit_length())
