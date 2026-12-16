"""Exact finite checks. No asymptotic sharp higher abc constants are assumed."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd
def v2(n):
    assert n
    return (abs(n)&-abs(n)).bit_length()-1
def ord2(x):
    return v2(x.numerator)-v2(x.denominator)
def gap(cuts,D):
    vals=sorted(map(sum,combinations_with_replacement([0,*cuts],D)))
    return min(y-x for x,y in zip(vals,vals[1:]))
def continuations(seed,n):
    d=[seed]
    for _ in range(n):
        d.append((3*d[-1]+d[-1]%2)//2)
    u=[Fraction(x<<i,3**i) for i,x in enumerate(d)]
    return d,u

total=0
for seed in [7,21,35]:
    d,u=continuations(seed,65)
    ones=[i for i in range(65) if d[i]%2]
    for m in range(1,5):
        for cuts in combinations(ones[1:12],m):
            for n in range(cuts[-1]+1,66):
                j=max(t for t in ones if t<n)
                den=3**(j+1)
                h=(d[n]<<n)//3**(n-1-j)
                z=[seed*den]
                for l,t in zip((0,*cuts),(*cuts,n)):
                    c=d[t]*2**(t-l)-d[l]*3**(t-l)
                    assert c==sum(2**(i-l)*3**(t-1-i) for i in range(l,t) if d[i]%2)
                    a=(u[t]-u[l])*den
                    assert a>0 and a.denominator==1
                    assert ord2(a)==l
                    assert ord2(u[l]-u[n])==l
                    assert 3**l*3**(t-l)*a==c*(2**l)*den
                    z.append(int(a))
                assert h==sum(z) and gcd(*z)<=seed and z[-1]%3
                total+=1
print('split and terminal identities',total)
# Exact bound on the gap for an internal block of positions.
d,u=continuations(7,500)
ones=[i for i in range(1,500) if d[i]%2]
for m in [2,3,4]:
    best=max((gap(s,3),s) for s in combinations(ones[0:140:4],m))
    delta,cuts=best
    assert delta>1
    print('m, gap and cuts',m,delta,cuts)
    for n in range(cuts[-1]+1,501):
        for start in range(m+1):
            y=[u[s]-(u[n] if i>=start else 0) for i,s in enumerate(cuts)]
            # Every translated variable for the final cluster retains order s.
            assert [ord2(z) for z in y]==list(cuts)
            assert gap([ord2(z) for z in y],3)==delta
# A genuine resonance on the orbit. Inside three consecutive ones, 3 times
# the second gap equals twice the first. Both interior cuts are adjacent.
n=0
for s in ones:
    if s+2<=500 and d[s+1]%2:
        assert 3*(u[s+2]-u[s+1])==2*(u[s+1]-u[s])
        assert gap([s,s+1],1)==1
        n+=1
print('actual resonant triples',n)
# Test a degree-two family with unit coefficients at 2 and 3.
# No cancellation at both primes is necessary, regardless of the unit parts.
def v3(n):
    k=0
    while n%3==0:
        k+=1
        n//=3
    return k
def ord3(z):
    return v3(z.numerator)-v3(z.denominator)
d,u=continuations(7,2000)
ones=[i for i in range(2000) if d[i]%2]
adj=[i for i in ones if i>0 and d[i-1]%2]
s=max(combinations(adj[:180:3],2),key=lambda t:gap(t,4))
delta=gap(s,4)
assert all(ord3(u[t])==-t for t in s)
count=0
for l,t in zip(ones,ones[1:]):
    L=l+1
    F=t-L
    if l<=s[-1] or F<3 or 4*F>=delta:continue
    assert u[L]==u[t] and ord2(u[L])==t and ord3(u[L])==-L
    # For every support of degree <=2 at least one valuation minimum is unique.
    vals=[(0,0)]+[(ord2(u[j]),ord3(u[j])) for j in (*s,L)]
    mono=[(a+c,b+d) for (a,b),(c,d) in combinations_with_replacement(vals,2)]
    for mask in range(1,1<<len(mono)):
        z=[v for i,v in enumerate(mono) if (mask>>i)&1]
        assert any(col.count(min(col))==1 for col in zip(*z))
    count+=1
assert count>0
print('finite degree-2 test: cuts, gap, zero runs, supports per run',s,delta,count,1023)
