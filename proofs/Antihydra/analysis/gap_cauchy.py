"""Real Cauchy transform on the exact seed interval and its nested gaps.
The height window is fixed by y_0=7 and 7 -> 11 -> 17 -> 26 -> 39.
No presumed limit or estimate on the full vertical trace is used.
"""
from fractions import Fraction as Q
from one_sided_sine import sinc,t,beta,p,P,D
from weighted_energy import orbit
from math import factorial

d=Q(7,8)
def exp_pair(x,terms=15):
    assert 0<=x<=1
    a=b=Q(1)
    for i in range(1,terms+1):
        b=b*x/i
        a+=b
    return a,a+2*b*x/(terms+1)

def log_pair(x,n=14):
    assert 1<=x<=2
    y=(x-1)/(x+1)
    a=sum(2*y**i/i for i in range(1,2*n,2))
    return a,a+2*y**(2*n+1)/(2*n+1)/(1-y*y)

def envelope(n=4096):
    # exp(g(s)) = ((3-2s)/(2+2s)) sinc(1-s)/sinc(1+s).
    # sinc is decreasing on [0,2], with its argument scaled by pi/3.
    low=Q(2);high=Q(1)
    for i in range(n):
        a,b=Q(i,n),Q(i+1,n)
        f=(3-2*b)/(2+2*b)*sinc(1-a)[0]/sinc(1+a)[1]*exp_pair(d*a)[0]
        h=(3-2*a)/(2+2*a)*sinc(1-b)[1]/sinc(1+b)[0]*exp_pair(d*b)[1]
        low=min(low,f)
        high=max(high,h)
    L=log_pair(low)[0];H=log_pair(high)[1]
    return L,H
if __name__=='__main__':
    L,H=envelope()
    print('lower upper and slope to 6 places, rounded outward:',
          L*10**6//1,-(-H*10**6//1), (2*L-H)*10**6//3)

# G_i = log |sin(pi(1/3-beta^i z/2))/sin(pi(1/3+beta^i z/2))|.
# psi(s)=log |(1-s)/s|, s_i = beta^i z - y_i.
# G_i - psi(s_{i+1}) + psi(s_i) + 3d Re(s_{i+1}-s_i)
# is g(s)+d Re(s) for u_i=0, its negative at 1-s for u_i=1.
# Here s=s_{i+1} and g denotes log modulus with real exp(g) from envelope().
ell=Q(3713,10000)
top=Q(4428,10000)
rate=Q(999,10000)
A=Q(1,2)
lo=39*t**4
hi=40*t**4
def constants(L,H):
    assert lo==Q(208,27) and hi==Q(640,81)
    assert ell<L<=H<top and (2*ell-top)/3>rate
    # y_0=7, hence Re(s0)>1/2 and its vertical correction is monotone.
    assert lo-7>Q(1,2) and hi<8
    # sinc product at x+i v, 0<=x<=2. Its log gain is nonnegative
    # and <= (v^2/2) sum_{j>=1} ((3j-x)^(-2)+(3j+x)^(-2)).
    # First pair <= 1+1/9, the rest <= sum_{j>=2}1/(2j^2)<=1/2.
    assert (1+Q(1,9)+Q(1,2))/2<1
    # For (3-2s)/(2+2s) log gain lies in [-v^2/2,2v^2].
    internal=3*A**2/(1-t*t)
    assert internal==Q(27,20)
    # Beyond index n, the absolute sum of G_i is at most
    # 2 q / ((1-q)(1-sqrt(q))) with q=exp(-pi/2).
    q=Q(21,100);h=Q(46,100)
    assert sum((p/2)**j/factorial(j) for j in range(9))*q>1
    assert q<h*h and 2*q<(1-q)*(1-h)
    # |psi(s_n)|<=log(5)/2<.81 and -psi(s_0)>.7 for n>=4.
    cap=Q(81,100)
    assert exp_pair(cap)[0]**2>5
    assert ((8-lo)**2+(A*t**4)**2)*exp_pair(Q(7,10))[1]**2<(lo-7)**2
    # Terminal lower bound and suffix lower bound. The height correction
    # -psi(s_0) increases as the height falls, even for comparison n<4.
    loss=internal+1+cap
    assert (ell+top)/3+Q(7,10)-3*d*(8-lo)-loss>-3
    assert 2*loss+3*d<9
    return loss

def control(a,F):
    # No floating evaluation of the infinite trace is needed. The bounds hold
    # for every continuation of the exact rational endpoint interval.
    Y,K=orbit(a,F)
    H=Y[-1]
    assert H<<F == (a-1)*3**F+sum(((y&1)<<i)*3**(F-1-i) for i,y in enumerate(Y[:-1]))
    x=H*t**F;w=(H+1)*t**F
    assert all(y<=x*beta**i<w*beta**i<=y+1 for i,y in enumerate(Y))
    assert all(3*k>=i for i,k in enumerate(K[:-1]))
    if a!=8:
        assert (a,F,H,''.join(str(y&1) for y in Y[:-1])) in [
          (6,4,27,'1000'), (10,7,162,'1010000'), (30,10,1701,'1001100000')]
        assert 3*K[-1]+1==F and (w<lo or x>hi)
        assert all(3*(K[-1]-k)<F-i for i,k in enumerate(K[:-1]))
        print('control',a,F,'outside phase window',x,w)
    else:
        assert Y[0]==7 and lo<=x<w<=hi
        assert F==400 and K[-1]==211
        # Upper from the actual counts, including errors and both endpoints.
        assert exp_pair(Q(4,5))[0]**3>Q(73,8)
        v=(F-K[-1])*top-K[-1]*ell+Q(316,100)+Q(12,5)+3*d
        assert v<rate*F-3
        print('ordinary prefix',a,F,'uniform trace <',float(v),'failure needs >',float(rate*F-3))
if __name__=='__main__':
    print('one terminal and two terminal losses at most',float(constants(L,H)),float(2*constants(L,H)+3*d))
    for a,F in [(6,4),(10,7),(30,10),(8,400)]:
        control(a,F)
