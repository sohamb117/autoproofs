"""Independent baby-step giant-step check for the dictionary coverage."""
from itertools import combinations
mod=2**35
# Two tables of 2^16 baby steps. Use a 16-bit projection of the target
# to choose a baby and then recover the giant index by a second table.
# 3 mod 2^18 has order 2^16. The remaining unit is 1 mod 2^18.
size=2**16
baby={}
for coset in (1,5):
    x=coset
    for i in range(size):
        baby[x%(4*size)]=(coset,i,pow(x,-1,mod))
        x=3*x%mod
assert len(baby)==2*size
giant={}
x=1;g=pow(3,size,mod)
for j in range(2**17):
    giant[x]=j*size
    x=x*g%mod
assert len(giant)==2**17 and x==1
for k in (10,11):
    logs={1:[],5:[]}
    for sub in combinations(range(1,21),k-2):
        pos=(0,)+sub+(21,)
        if any(i>3*j for j,i in enumerate(pos)):continue
        C=sum(2**i*3**(21-i) for i in pos)
        cls,i,inv=baby[C%(4*size)]
        index=i+giant[C*inv%mod]
        assert cls*pow(3,index,mod)%mod==C%mod
        logs[cls].append(index)
    for cls,L in logs.items():
        L.sort()
        gaps=[b-a for a,b in zip(L,L[1:]+[L[0]+2**33])]
        print(k,cls,len(L),max(gaps))
        assert max(gaps)<=2_900_000
