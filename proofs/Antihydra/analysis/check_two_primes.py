"""Directional witnesses through one million steps, using two fixed primes."""
from check_harmonic import orbit,N

def hits(seed,bits):
    r=seed%95
    count=0
    for w in bits:
        nxt=(3*r+w)*48%95
        hit=any(pow(6*r*nxt,(p-1)//2,p)==p-1 for p in (5,19))
        assert not hit or w
        count+=hit
        r=nxt
        yield count

def run():
    bits=orbit(7,N)[1]
    for n,h in enumerate(hits(7,bits),1):
        assert h*3>=n
        if n>=10000:assert h*1000>=341*n
    print(N,h)
    assert h==341848
    test=list(hits(21,orbit(21,4)[1]))
    print('gap 21',test)
    assert 3*test[-1]<4

if __name__=='__main__':run()
