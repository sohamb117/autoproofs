"""Exact parity and floating-point diagnostic for the Antihydra note."""
from math import sin, pi, comb
from sys import argv
N = int(argv[1]) if len(argv)>1 else 1000000
assert N >= 1000
bits = bytearray()
x = 8
for _ in range(N+110):
    bits.append(x & 1)
    x += x >> 1
f = 0.
for i in range(N+109,N-1,-1):
    f = (2*f+1-bits[i])/3
sines = [0.]*N
for i in reversed(range(N)):
    f = (2*f+1-bits[i])/3
    sines[i] = (2*bits[i]-1)*sin(pi*f)
odd=0
best=(0,1)
total=0.
peak=(0.,0)
for i,s in enumerate(sines,1):
    odd+=bits[i-1]
    if 3*odd>2*i: raise ValueError(('failure',i))
    p=(1+s)/2
    total+=sum(comb(7,j)*p**j*(1-p)**(7-j) for j in range(4,8)) + (1-s*s)**4/2
    if i>=1000:
        if odd*best[1]>best[0]*i: best=odd,i
        peak=max(peak,(total/i,i))
print('N, odd count, balance:',N,odd,2*N-3*odd)
print('max odd fraction since 1000 (numerator, denominator):',best)
print('majorant mean, peak since 1000 and its index (floating point):',total/N,peak)
