"""Find exact endpoint exceptions using meet in the middle on neutral triples."""
from bisect import bisect_left
from local_certificate import separate

def orbit(x,n):
    b=0; bits=[]
    for i in range(n):
        bits.append(x&1)
        b+=2-3*(x&1)
        if b<0:break
        x+=x//2
    return bits,b

def example(m=1024,d=16,r=12,ell=7,h=600):
    L=m-d
    N=m+r
    assert separate(m,r,ell)[0] and N%3==1
    bits,b=orbit(8,h)
    assert b>=0
    while b<2: bits.append(0);b+=2
    bits += [1]*(b-2)
    start=len(bits)
    assert (N-start-3)%3==0
    triples=(N-start-3)//3
    bits += [1,0,1]*triples+[1,1,1]
    Q=1<<N
    offset=0
    inv3=pow(3,-1,Q)
    for w in bits[::-1]: offset=(2*offset+w)*inv3%Q
    # Change 101 to 011 at selected blocks.
    def sums(js):
        out=[0]
        for j in js:
            i=start+3*j
            delta=-(1<<i)*pow(inv3,i+2,Q)%Q
            out+=[(t+delta)%Q for t in out]
        return out
    left=sorted(sums(range(16)))
    right=sums(range(16,32))
    for y in right:
        k=bisect_left(left,(-offset-y)%Q)
        x=(offset+y+left[k%len(left)])%Q
        if 1<=x<=1<<L:
            assert x!=8 and (x-8)%(1<<h)==0
            w,b=orbit(x,N)
            assert len(w)==N and b==-1
            assert orbit(x,N-1)[1]==0
            print('L,d,N,h,bit length:',L,d,N,h,x.bit_length())
            print('smallest positive seed in its class:',x)
            return x
    raise ValueError('Search exhausted')
if __name__=='__main__': example()
