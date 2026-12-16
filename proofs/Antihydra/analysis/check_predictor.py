"""Rational checks of renewal weights and periodic-reference identities."""
from fractions import Fraction as F
from itertools import product
z=F(3,5)
w=[0,F(3,1000),F(8,100),F(88,1000)]+[F(81,1000)]*20
L=F(12463,10000)
assert z*(1+4*(sum(w[i]/L**i for i in (1,2,3))+w[4]/L**3/(L-1)))<L
def G(g,u):
    return (u**g if g<=10 else 0)+sum((j+1)*u**j*w[g-j] for j in range(min(g,8)))
# For g>=11 retain j=0,...,7 where all weights equal .081.
for g in range(1,12):
    # Rational tangents to the convex polynomial at a near minimizer,
    # comparing the minimum of (A+B*u)/u^.75 on the positive axis.
    a=[0,'.009','.21849','.28767','.28836','.28023','.27563','.27377','.27309','.27286','.27305','.27316'][g]
    x=F(a)
    B=(g*x**(g-1) if g<=10 else 0)+sum(j*(j+1)*x**(j-1)*w[g-j] for j in range(1,min(g,8)))
    A=G(g,x)-B*x
    assert A>0 and B>0
    t=3*A/B
    assert (A+B*t)**4>=F('.275')**4*(t/z)**3
def lnupper(x):
    t=(x-1)/(x+1)
    return 2*sum(t**i/i for i in range(1,101,2))+2*t**101/(101*(1-t*t))
c=F('7.102')
assert F('.585')/F('.96')+F('1.585')*F('1.75')/c < F('.99994')
assert 3**1000<2**1585
rate=c*lnupper(L)+lnupper(F(1)/(z*F('.275')))
print(float(rate),float(1/(rate*lnupper(F('1.96')))))
assert rate<F('3.3656')
assert F('.4414')*F('3.3656')*lnupper(F('1.96'))<1

for p in range(1,8):
    Q=3**p-2**p
    for pattern in product((0,1),repeat=p):
        r0=sum(v*2**j*3**(p-1-j) for j,v in enumerate(pattern))
        x=8
        r=r0
        total=3*(Q*x-r)
        for j in range(20):
            v=pattern[j%p]
            bit=x%2
            total+=Q*(v-bit)*F(2,3)**j
            x=3*x//2
            assert (3*r-Q*v)%2==0
            r=(3*r-Q*v)//2
            assert 0<=r<=Q and total==3*F(2,3)**(j+1)*(Q*x-r)
            if (j+1)%p==0: assert r==r0
print('exact checks passed')

# Check the two possible real-height margins and effective product saving.
alpha=F('.585')
assert alpha*(1/F('.96')+F('.1'))<F('.669')
assert F('.669')-F('.90')+F('1.585')*F('.12')<F('-.008')
assert F('.610')-1+F('1.585')*F('.24')<F('-.008')
assert F(3,501)<F('.008')
for N in range(1,11):
    x=8
    word=[]
    for _ in range(N):
        word.append(x%2)
        x=3*x//2
    for p in range(1,min(N,5)+1):
        for v in product((0,1),repeat=p):
            errors={j for j in range(N) if word[j]!=v[j%p]}
            diff={j for j in range(N-p) if word[j]!=word[j+p]}
            assert diff<=errors|{j-p for j in errors}
print('shift and product checks passed')
