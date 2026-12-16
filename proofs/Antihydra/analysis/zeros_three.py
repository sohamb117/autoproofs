"""Numerical sign-scan diagnostic for the finite-zero formula. Requires python-flint.
Missing zeros are possible. This is not a certification of completeness."""
from math import factorial,comb,log,pi,sin,cos,sqrt,gcd,ceil
from flint import dirichlet_char, ctx
ctx.prec=56

def kernel(m):
    # The Irwin-Hall density at the center, rescaled.
    b=2*m*sum((-1)**k*comb(m,k)*(m//2-k)**(m-1) for k in range(m//2))/factorial(m-1)
    def H(t):
        z=t/(4*m)
        return 2*cos(t*log(3))*(sin(z)/z if z else 1)**m/b
    return H

def scan(D,u,m,steps=16):
    chi=dirichlet_char(D,u)
    assert chi.is_real() and chi.is_primitive() and not chi.parity()
    H=kernel(m)
    f=lambda t:float(chi.hardy_z(t).real)
    count=0
    total=0.
    last=f(0.)
    for i in range(1,8*m*steps+1):
        b=i/steps
        new=f(b)
        if new*last<0:
            a=(i-1)/steps
            for _ in range(23):
                mid=(a+b)/2
                if f(mid)*last<0:b=mid
                else:a=mid
            total+=2*H((a+b)/2)
            count+=1
        last=new
    return count,total

if __name__=='__main__':
    pairs=[((44,43),(88,43)),((17,16),(136,101)),((104,77),(13,12)),((40,29),(5,4))]
    m=4*ceil(log(64*len(pairs),2))
    print('m, T',m,8*m,flush=True)
    d=7
    for left,right in pairs:
        M=3*d//2+1
        n,U=scan(*left,m)
        l,V=scan(*right,m)
        score=sqrt(3)/(4*log(3))*(V-U)
        print('M, positive zero counts, trace, expected',M,n,l,score,1-2*(d%2),flush=True)
        d=(3*d+1)//2
