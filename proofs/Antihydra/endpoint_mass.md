# Prime pairs with a fixed initial sum and a variable terminal sum

Research proof for independent review. This replaces the variable reflection in [reflected.md](reflected.md) by the **same integer −6** at every horizon. There is no prescribed path, first-hit test, disjointness condition, or input from the computed orbit of seven in the prime statistic. The remaining inequality is pointwise and open. The prime transfer assumes [the reported Dirichlet GRH](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L140-L196), which I have not independently audited.

## A test with a gap

Let $H(x)=\lfloor3x/2\rfloor$ and $e(x)$ count even inputs at times $0,\ldots,N-1$. Since $H(x)-1=T(x-1)$ with $T(y)=\lceil3y/2\rceil$, the desired inequality is $3e(8)\ge N$. Use
$$
 N=3k+1\ge10^6,\quad Q=2^N,\quad R=3^N,\quad J=2k+1,
 \qquad X=2^{4k+2}N^6.
$$
For each prime $X/64<p<X$ define
$$
 L(p)=\frac{\ln p}{\sqrt p}\min(\ln(X/p),\ln(64p/X)),\qquad
 A(p)=\frac{\varphi(Q)L(p)}{\sum_l L(l)}2^{-e(p)}
$$
with the same range of primes in the denominator. The factor $2^{-e(p)}$ is the proposed tilt $(4/3)^{N-e(p)}(2/3)^{e(p)}$ divided by $(4/3)^N$.

For each $z\bmod R$ sum $A(p)A(q)$ over ordered prime pairs satisfying
$$
 p+q\equiv-6\pmod Q,\qquad e(p)+e(q)\ge J,\qquad
 H^N(p)+H^N(q)\equiv z\pmod R.
$$
Call this mass $F(z)$. Put $t=\lceil\log_4(16N)\rceil$. Then under GRH,
$$
 \begin{array}{lll}
 3e(8)\ge N &\Longrightarrow& \max_z F(z)<.251,\qquad \sum_z F(z)^t<.08,\\
 3e(8)<N &\Longrightarrow& \max_z F(z)>.999,\qquad \sum_z F(z)^t>.99 .
 \end{array} \tag{1}
$$
Thus a sufficient upper bound for every candidate horizon is $1/2$ on either statistic. The [finite check](check.py) covers the initial range. The test includes the case of a previous failure and the orbit continued past it. It also works for any even target $x$ after replacing $-6$ by $2-x$. In particular the test for shifted seed 21 uses $-20$.

## Why the two sums suffice

First sum over odd residues once each with weight $2^{-e(p)}$ and denote the resulting mass by $F_0$. Both the count and the terminal residue depend only on the input modulo $Q$ by the affine recurrence. Let $u,v$ be the indicators of even terms of the two $H$ orbits, equivalently parity words of $p-1,q-1$ under $T$. Define
$$
 D(c)=\sum_{i<N} c_i 2^i3^{N-1-i},\qquad c=u+v .
$$
Binary parity words biject to seed residues by $y\equiv-3^{-N}D(u)\pmod Q$ for $y=p-1$. Indeed the first differing bit gives the exact valuation of a difference of $D$ values. The first bit is zero for odd $p$. For even target $x$ the two sum conditions are precisely
$$
 D(c)\equiv 3^N x\pmod Q,\qquad D(c)\equiv2^N(z-2)\pmod R .
$$
The second determines the ternary word $c$ uniquely by its last differing digit modulo 3. Conversely every split of such a word with $c_0=0$ works, subject to the combined count cutoff.

Let $j$ count digits 2 and $s$ count digits 1. Each nonempty cell has $2^s$ ordered splits of total even count $s+2j$, giving
$$
                         F_0(z)=4^{-j}. \tag{2}
$$
For prescribed positions of the 2s there is at most one word satisfying the first congruence. A first difference elsewhere would have magnitude one at that digit. So at most $\binom Nj$ cells occur at level $j$.

With no 2s, the only candidate is the parity word of $-x$ under $T$. Since $T(-x)=-H(x)$, this word has $N-e(x)$ ones and first digit zero. The cutoff retains it exactly when $N-e(x)\ge J$, equivalently $3e(x)<N$. This proves the gap between 1 and $1/4$. Furthermore, writing $I=\mathbf1_{3e(x)<N}$,
$$
 0\le \sum_z F_0(z)^t-I\le(1+4^{-t})^N-1
 \le \exp(1/16)-1<.065 . \tag{3}
$$
The logarithmic power handles all the overlaps together without testing where they occur.

## Prime transfer including the whole moment

Use [the spectral estimate and revised prime power bound in reflected.md](reflected.md), which give $W=\sum L(p)>\sqrt X/10$ and $|\sum L(p)\chi(p)|\le100N$ for nonprincipal characters modulo $Q$. The smoothing and the use of GRH in the explicit formula are detailed in [section 2 of shifted_pairs.md](shifted_pairs.md). For odd classes $a$ write
$$
 1+\delta_a=\frac{\varphi(Q)}{W}\sum_{p\equiv a\ (Q)} L(p).
$$
By orthogonality,
$$
 \|\delta\|_2\le 1000NQ/\sqrt X\le (1000/N^2)2^{J/2}.
$$
Here norms use counting measure. Pairing $a$ with $b=2-x-a$ is a permutation on odd residues. In a retained cell let $C=s+2j\ge J$, and $D_z^2$ be the sum of $|\delta_a|^2$ over its $2^s$ first coordinates. Reflection preserves each cell. By Cauchy,
$$
 |F(z)-F_0(z)|\le 2^{-C}(2\cdot2^{s/2}D_z+D_z^2).
$$
Since cells have disjoint first coordinates and $s\le C$, this yields
$$
 \|F-F_0\|_t\le \|F-F_0\|_2
 \le 2\epsilon+\epsilon^2,\qquad \epsilon=1000/N^2 .
$$
The same bound holds in supremum norm. The difference of the $t$th powers of the two norms is at most
$t(2\epsilon+\epsilon^2)(1.065^{1/t}+2\epsilon+\epsilon^2)^{t-1}<.001$
since $t\le N$. This proves (1). The argument works without change for the exact cutoff $e(p)+e(q)=J$, detecting $e(x)=k$.

## Why adding the cells before taking the power fails

At $N=19$ and $x=8$ the exact cutoff gives 9896 ordered residue pairs of individual weight $1/8192$. Their total exceeds one despite survival, while the largest cell has mass $1/16$. For the inequality cutoff the total is $3.4667675495147705$ and the same peak holds.

There is an asymptotic obstruction even with the exact cutoff. Given any fixed surviving prefix of seven there exist, for all sufficiently large candidate lengths, odd multipliers $a$ with shifted seed $7a$ sharing the prefix and surviving through $N$, for which at $x=7a+1$,
$$
             \sum_z F_0(z)\ge (9/8)^{N-o(N)} .
$$
The same growth lower bound holds for prime weights under GRH.

To see this, prescribe the given shifted word and append $\lceil1000\ln N\rceil$ ones as a buffer. Write $L$ for the new prefix length. On these positions force $c$ to equal the complement of the prescribed bits. Its splits have total residue weight one. On the remaining $m=N-L$ positions choose each bit of each word independently with probability $1/3$ of being 1. Their joint law is exactly their weight $2^{-\sum c_i}$ divided by $(9/4)^m$.

Every pair determines an even target $x\bmod Q$ by the initial sum. Its shifted word begins with the prescribed prefix by inversion. At each subsequent step, conditional on all earlier digit pairs, the shifted bit is either the parity of $c_i$ or its complement. Indeed lower digits fix the carry, and changing $c_i$ by one toggles the bit by the first-difference formula. Its conditional probability of being 1 is therefore at least $4/9$. For the walk with increments $2,-1$, $(.9)^{\rm balance}$ is a supermartingale, since $(4/9)(.9)^2+(5/9)/.9<1$. The probability of any subsequent failure is at most $(.9)^{2\lceil1000\ln N\rceil}$ by stopping. Meanwhile $\sum_{i\ge L}c_i$ has distribution $\mathrm{Bin}(2m,1/3)$, and hitting the required exact total after the prefix has probability $\gg m^{-1/2}$ by Stirling since the displacement from the mean is $O(\ln N)$. Subtract the probability of failure.

There are at most $2^m$ targets with the fixed prefix. Dividing the remaining total weight by their number proves the claim. Every target can be realized by an odd multiplier since 7 is a unit modulo $Q$. For the prime version, sum the cell errors over the selected target at the exact cutoff. With $U=\sum_z F_0(z)$, Cauchy gives a total absolute error at most $2\epsilon\sqrt U+\epsilon^2$ as all $C=J$. Thus this obstruction survives prime averaging. It does not show that the prime total grows exponentially for multiplier one.

## Checks and outstanding problem

[check_endpoint_mass.py](check_endpoint_mass.py) exhausts every even target residue at horizons 4, 7, 10 and checks five targets at each of 13, 16, 19 for both cutoffs. It verifies the terminal masses by direct iteration, including the false alarm at 19 and the deficit at shifted input 21 at length 4. The finite checks concern the residue model only.

The remaining issue is controlling concentration at input sum $-6$ without decoding the unique overlap-free word. Equations (2) and (3) show why treating the two terminal outputs as independent or replacing the moment by a first moment would lose the pointwise question. No such concentration bound has been proved here.
