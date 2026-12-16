"""Verify the finite seed-seven smooth partition and weighted interpolation budget."""
from pathlib import Path
from math import prod
n,X,R,*lengths=map(int,Path(__file__).with_name("whole_path.txt").read_text().split())
assert (n,X,R,len(lengths))==(10**6,15000,83043,39653)
assert min(lengths)>=8 and max(lengths)<=39 and R+sum(lengths)==n
# Division by every integer suffices to verify smoothness.
S=bytearray(b'\1')*(X+1)
primes=[]
for i in range(2,X+1):
    if S[i]:
        primes.append(i)
        for v in range(i*i,X+1,i):S[v]=0
pbits=prod(primes).bit_length()
d=7
ones=0
def nextbit(i):
    global d,ones
    w=d&1
    d+= (d>>1)+w
    ones+=w
    assert 3*ones>=i+1
    return w
for i in range(R):nextbit(i)
i=R
for length in lengths:
    C=0
    for j in range(length):
        C=3*C+((1+nextbit(i))<<j)
        i+=1
    for p in primes:
        while C%p==0:C//=p
        if C<=X:break
    assert C<=X
assert i==n
m,D=2300,159000
q=m+len(lengths)
s=D//(m+1)
assert R-s>=D//2+m and q*20<854000
# Number of displaced boundaries <= s, changed blocks <= 2s.
# Total increment of changed lengths <= s.
cost=(1585*(R+79*s)+999)//1000 + m+2+2*s+pbits
fac=prod(range(1,q+1)).bit_length()
v=(d-1).bit_length()
margin=n-fac-(v+101*cost+99)//100
assert margin>220000
print('ones, q, sum of prime bits rounded up, factorial bits, height margin:',ones,q,pbits,fac,margin)
