"""Finite certificate parameters."""
from math import comb
G=3_000_000
d=7
k=0
for i in range(10005):
    k+=d%2
    d=(3*d+d%2)//2
    assert 3*k>=i+1
assert d%2 and k==4955
M=2**27
n=10005+3309*M+33*100000+1
q=1+k+102*M+100000
# q! <= q^(q+1) 2^(-1.44*q+2)
assert 2**38<n<2**39 and q<2**34 and q//180<=M and 2*q*39<3*n
assert 2**1584<3**1000<2**1585
# Worst-case dictionary upper bound, all words of length 22 beginning and ending with 1.
S=1000+35*(comb(20,8)+comb(20,9))
# primitive loss = log2(7)+G log2(3), v <= 8(3/2)^n 3^(2G)
loss=3+1.585*G
margin=n-loss-.01*(3+.585*n+3.17*G)-1.01*(6+S)-(30.56*q+36)
assert 100000*(n-3)-158500*G-(3000+585*n+3170*G)-101000*(6+S)-100000*(36)-3056000*q>4000*n
print(n,q,M,S,margin/n,2*G/n)
for word in ('111','1011'):
    c=sum(int(w)*2**j*3**(len(word)-1-j) for j,w in enumerate(word))
    print(word,c,c%8)
assert len({c*pow(3,j,1024)%1024 for c in (19,47) for j in range(256)})==512
