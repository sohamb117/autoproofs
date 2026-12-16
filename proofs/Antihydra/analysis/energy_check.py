"""Lower bounds for the symmetric Fourier energy, using integer arithmetic only."""
from math import factorial
from sys import argv
from array import array
N=int(argv[1]) if len(argv)>1 else 100000
L=12
STEP=10
D=1<<48
G=1<<15
S=1<<50
def gfloor(j):
    # g=-3/(2*pi^2) log((2+cos(2*pi*x))/3). 333/106 < pi < 355/113.
    # Even-order polynomial of degree 16 is an upper bound on cos on [0,pi].
    t=2*333*j
    b=106*G
    den=b**16*factorial(16)
    c=sum((-1)**i*(factorial(16)//factorial(2*i))*t**(2*i)*b**(16-2*i) for i in range(9))
    y=(den-c)*S//(3*den)
    assert 0<=y<=2*S//3
    term=y
    total=0
    for n in range(1,21):
        total+=term//n
        term=term*y//S
    return (3*113**2*total)//(2*355**2)
table=[gfloor(i) for i in range(G//2+1)]
assert all(x<=y for x,y in zip(table,table[1:]))
d=7
w=bytearray()
for i in range(N+100):
    w.append(d&1)
    d+=(d+1)//2
q=array('q',[0])*N
lo=0
hi=D
for i in range(N+99,-1,-1):
    lo=(w[i]*D+2*lo)//3
    hi=(w[i]*D+2*hi+2)//3
    if i<N:
        assert hi-lo<=4
        q[i]=lo
base=0
lags=[0]*L
score=0
best=None
last=0
for i in range(N):
    z=q[i] if not w[i] else max(0,D-q[i]-4)
    base+=table[z*G//(2*D)]
    for m in range(1,L):
        k=STEP*m
        if i>=k:
            dist=abs(q[i]-q[i-k])
            j=max(0,min(dist,D-dist)-4)*G//D
            lags[m]+=table[j]
    score+=3*w[i]-1
    assert score>=0
    n=i+1
    if n%3==1 or n==N:
        # Multiplying W by L^2/4=36.
        val=864*base+sum((L-m)*lags[m] for m in range(1,L))
        slack=val-(32*n+36)*S
        if n%3==1:
            if slack<=0:last=n
            if n>=10000 and (best is None or slack*best[1]<best[0]*n):best=(slack,n)
        if n in (10000,100000,N):
            print('n, energy/n lower bound, base/n, balance',n,val/(36*S*n),24*base/(S*n),score,flush=True)
print('last candidate not certified by energy',last)
if best:print('minimum normalized slack since 10000',best[0]/(36*S*best[1]),'at',best[1])
