"""Integer comparisons for the bound on two sets of rows."""
from fractions import Fraction as R

N0 = 156000


def check():
    # .584 < log2(3/2) < .585
    assert 3**125 > 2**198
    assert 3**200 < 2**317
    # log2(1024*n) < n/5000 on n>=N0. The LHS divided by n decreases.
    assert (1024*N0)**5000 < 2**N0
    h, d, gap = R(6,1000), R(364,1000), R(58,1000)
    m, slack = R(1,8), R(1,5000)
    assert 1-5*(m+R(4,N0))+gap-R(1,N0)>d
    assert 2*m-gap>h+slack
    assert R(584,1000) > d*R(1585,1000)+h+slack
    assert R(3725,1000)*m > R(585,1000)*(1-3*m)+h+gap*R(1585,1000)+slack
    assert R(1021,1000)*m > h+gap*R(1585,1000)+2*slack
    # Rank exceeds .35 n
    assert d*(h-R(1,N0)) > R(35,100)*(h+slack)
    assert max(3*(m+R(4,N0))-gap+R(1,N0),d+R(1,N0)-gap+R(1,N0)) < R(32,100)


def data(n):
    m=4*((n+31)//32)
    a=n-3*m
    d=364*n//1000
    ell=58*n//1000
    return (d,range(a-2*m+ell,a),range(a+ell,n))


def parity_word(n):
    y=7
    word=[]
    for _ in range(n):
        word.append(y%2)
        y=(3*y+1)//2
    return word


def example(n):
    d,left,right=data(n)
    word=parity_word(n)
    # A bit in position n-1-i of the integer is u_i.
    code=int(''.join(map(str,word)),2)
    mask=(1<<(d+1))-1
    pivots={}
    for interval in (left,right):
        for i in interval:
            row=(code>>(n-1-i))&mask
            while row:
                j=row.bit_length()-1
                if j not in pivots:
                    pivots[j]=row
                    break
                row^=pivots[j]
    print(n,d+1,len(pivots))
    assert len(pivots)*100 > 35*n


if __name__=="__main__":
    check()
    print("Rational exponent bounds passed. Sample N, columns, rank modulo 2")
    for n in (512,1024,4096,8192):
        example(n)
