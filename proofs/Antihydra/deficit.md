# The missing degree on polynomial ratio curves

**Update.** [The rational approximation argument](ratio_exclusion.md) excludes the degree-six candidate and every case through endpoint degree nine on sequences of separated cuts. The degree search below uses the earlier, weaker necessary conditions.

This note extends the [curve radical argument](curve_radical.md). The geometric bounds assume [Theorem A of the December Vojta manuscript](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L239-L251), which I have not audited. The radical upper bound and digit counting lemma are elementary.

Use $a=2/3$, $b=\log_2 3$, $\alpha=b-1$, $2d_{l+1}=3d_l+w_l$, $w_l=d_l\bmod 2$, $d_0=7$, $U_l=a^l d_l$. Take $0<i<j<N$ with $w_i=w_j=1$, $X=U_i,Y=U_j,Z=U_N$, $t=Y/X$, $u=Z/Y$. Let $I,J,K$ be one plus the last one before $i,j,N$, respectively, so $X,Y,Z$ have reduced denominators $3^I,3^J,3^K$. Let $R$ count each prime of 42 and of the reduced numerators of $X-7,Y-X,Z-Y,Z$ once by multiplication. The targeted height is $\log_2(2^Nv)=bK+O(1)$, where $Z=2^Nv/3^K$.

## What a deficient polynomial must look like

Fix $u=g(t)$ for a nonconstant rational-coefficient polynomial, write $f(t)=tg(t)$ and $H=\deg f$. Consider occurrences with $i,j-i\to\infty$. Then $g(1)=1$ and $j=si+O(1)$ for $s=\operatorname{ord}_1(g-1)\ge2$ by real sizes. In particular $g(t)>1$ immediately to the right of 1. The previous proof gives $\log_2 R\ge bK-o(N)$ unless
* every finite critical value of $g$ lies in $\{0,1\}$, and
* $g(0)$ is 0 or 1.

Indeed the [Riemann–Hurwitz formula](https://stacks.math.columbia.edu/tag/0C1B) gives $H+1$ geometric points above $0,1,\infty$ in exactly this deficient case, one short of the required $H+2$. The case $g(0)=1$ cannot persist because $v_2(t)=j-i\to\infty$, whereas $v_2(u)\ge N-j>0$. Hence $g(0)=0$. An even $s$ gives an interior maximum above one on $[0,1]$, impossible. Consequently $s\ge3$ is odd.

**A genuine height obstruction.** On every such deficient sequence
$$
 \boxed{\log_2 R\le bK-(s-b)i+O_g(1).} \tag{1}
$$
Thus merely improving the height argument on the same tuples cannot deliver the targeted estimate if they occur infinitely often. The orbit has to exclude them or a proof must use a different partition.

To see this, put $D=J-I$ and $\delta=\sum_{p>3}\max(0,-v_p(t))\log_2 p$. We have $D\to\infty$ since $bJ\ge j-O(1)$, $I\le i$. The leading term at 3 yields $K=I+HD+O_g(1)$. For $p>3$ where $t$ has a pole, $Z=Xf(t)$ is integral, so $H\delta\le bI-i+O_g(1)$ by the leading term away from finitely many primes. At each fixed bad prime the same valuation bound has an additive constant, by dominance once the pole order is large.

Write $t=A/B$ in lowest terms. Its denominator has log $bD+\delta$ since $t$ has no pole at 2. The homogeneous product of distinct finite factors of $g(t)(g(t)-1)$ has degree $H$ after clearing denominators. It includes $A$ and $A-B$. The latter saves $\alpha i-O(1)$ bits in real size since $t-1\asymp a^i$, and the former loses $j-i$ bits upon stripping the 2-part. All remaining primes required for $R$ divide the numerators of $X$ or $X-7$, up to fixed primes. Indeed primes of $B$ outside 2 and 3 divide the numerator of $X$ (by $Xt=Y$), and $Y-X=X(t-1)$, $Z- Y=Xt(g(t)-1)$. Thus
$$
 \log_2 R\le bI+(bI-i)+H(bD+\delta)-(j-i)-\alpha i+O_g(1).
$$
Using the bound for $\delta$ and $I\le i$ gives (1). Since $K=O_g(i)$ and $N\le bK+O(1)$ the saving is linear in $N$.

## The first possible degree

There is a further restriction, conditional on Vojta:
$$
 j+\alpha i\le bJ+o(i).
$$
Use the [surface differential calculation](surface.md) on the $(X,Y)$ plane with $\omega=dX\wedge dY$. Include the coordinate axes and $Y-X=0$ and their poles in the resolved boundary. Genericity follows from [pair escape](pair_escape.md). At 2 the wedge of the two coordinate logarithms gives $i+j$, at 3 it gives $-b(I+J)$, and at infinity the wedge using $X,Y-X$ gives $\alpha i$, up to constants. For good $p>3$ with $p\mid X$ one necessarily has $p\mid Y$, by the leading term of $Xf(Y/X)$ and integrality of $Z$. The wedge pays the truncated contact and leaves at least $v_p(X)\log_2 p$. At other good primes the regular differential pays the contact. Fixed bad primes above 3 contribute at least $v_p(X)\log_2 p-O_g(1)$ with no truncation. The total extra contribution is $bI-i+O(1)$. This proves the inequality.

Write $m=\operatorname{ord}_0 f$. Now $v_2(Z)=i+m(j-i)+O_g(1)$ and $K=I+H(J-I)+O_g(1)$. Since $K\le N\le v_2(Z)$,
$$
 i+H(j-i)/b-o(i)\le K\le i+m(j-i)+O_g(1).
$$
Hence $3^m>2^H$, with equality impossible. Also $m\le H-s+1$ by counting the zeros of $g'$ at zero and one. The first possible degree is $H=6$, with $m=4,s=3$. These exhaust the derivative zeros, and normalization gives uniquely
$$
 \boxed{g(t)=10t^3-15t^4+6t^5.}
$$
In this case $j=3i+O(1)$, $K=6J-5I-1$, $v_2(Z)=4j-3i+1$ eventually. In particular $J\le(7/3)i+O(1)$ and $J\ge(1+2/b)i-o(i)$. There must be at least $2i/3-O(1)$ consecutive zeros immediately before the one at $j$.

## A suffix restriction with an exponential counting bound

For any last-one endpoint $L$ define the 3-adic integer
$$
 S_L=2a^{-L}U_L=14(3/2)^L+\sum_{r=0}^{L-1}w_{L-1-r}(3/2)^r .
$$
The seed term disappears modulo $3^L$. For $L=I,J,K$ the first bit is one. Let $c$ be the leading coefficient of $f$ and $v=v_3(c)$. Expansion at the pole of $t$ gives $K=I+HD-v$ eventually and
$$
 S_K\equiv c a^v S_J^H S_I^{1-H}\pmod{3^{D-O_g(1)}}.
$$
Indeed $t=a^{-D}S_J/S_I$ and all lower terms have a positive power of $a^D$ relative to the leading term. For the degree-six case this reads
$$
 S_K\equiv4S_J^6 S_I^{-5}\pmod{3^{D-1}}.
$$
Modulo 9 the possible suffixes are $1,7$. Thus $S_I\equiv7$ and $S_K\equiv1$, forcing $w_{I-2}=1$ and $w_{K-2}=0$ for sufficiently large samples.

**Counting lemma.** For any fixed integer $H\ge2$, any 3-adic unit $A_0$ and any $n$, among the $2^{n-1}$ length-$n$ words beginning with one, the fraction whose value $x=\sum_{r<n}w_r(3/2)^r$ has $A_0x^{1-H}$ represented by another such word modulo $3^n$ is
$$
 O_H(2^{-n/32}).
$$
The bound is uniform in the fixed middle word via $A_0=c a^v S_J^H$. Take $n\le\min(I,D-O_g(1))$. For actual deficient sequences one may take $n$ linear in $i$ since $bI\ge i-O(1)$ and $D\ge (s-1)i/b-o(i)$. This counts possible suffixes, with no assertion that the unique suffix from seven avoids them.

**Proof.** It suffices to take $n=2l$ by dropping a final bit. Write $W$ for all $l$-bit residues modulo $3^l$ in this digit system, allowing a leading zero. Every difference pattern in $\{-1,0,1\}^l$ gives a distinct residue by its first differing position. Hence the difference counts $r(z)=\#\{x,y\in W:x-y=z\}$ satisfy $\sum_z r(z)^2=6^l$, by multiplying the one-position squared counts $1,4,1$.

Fix the low $l$ bits, of value $x_0$, with first bit one. The high $l$ bits contribute $(3/2)^l w$ with $w\in W$. First-order expansion modulo $3^{2l}$ shows that the successful high inputs lie in
$$
 E=\{w\in W:\ M w+z_0\in W\},\qquad M=(1-H)A_0 x_0^{-H}
$$
for some translation $z_0$, or there are no successes. As $x_0$ varies, a slope modulo $3^k$ has probability at most $O_H(2^{-k})$ for $0\le k\le l$. Indeed two inputs with the same slope must agree modulo $3^{k-v_3(H(H-1))}$ by the valuation of the difference of $H$th powers of units congruent to one modulo 3. This follows directly by cubing and factoring off powers prime to 3. Each required digit fixes a bit.

Put $d=\lfloor l/8\rfloor$. Group $E$ by all but the first $d$ bits of its word. Let $T$ be the number of ordered pairs within groups. Then $|E|^2\le2^{l-d}T$. Diagonal pairs contribute at most $2^l$. There are at most $3^d$ possible nonzero differences $z$ of the grouped inputs, each with $v_3(z)<d$. For each such difference the number of pairs is at most $O_H(1)r(Mz)$, since multiplication by $M$ has kernel of bounded size. For $v_3(z)=k$ the largest atom of $Mz$ over low inputs is $O_H(2^{-(l-k)})$. There are $2\cdot 3^{d-k-1}$ differences at that valuation, since the first $k$ digits must be zero. Cauchy–Schwarz applied to the atom probabilities and the difference counts therefore gives
$$
 \mathbb E T\le 2^l+O_H\left(6^{l/2}\sum_{0\le k<d}3^{d-k}2^{-(l-k)/2}\right)
 =2^l+O_H(3^{l/2+d})=O_H(2^l).
$$
The geometric sum has ratio $\sqrt2/3$ and the final bound uses $3^5<2^8$. Taking square roots gives $\mathbb E|E|/2^l=O_H(2^{-d/2})$, proving the lemma.

[Finite checks](check_deficit.py) verify the degree search, derivative and leading coefficients, 1,728 rational evaluations and 43,690 modular linearizations. For the degree-six congruence modulo $3^{10}$, 5,890 of 262,144 ordered low-word pairs admit a terminal word. These checks do not verify Vojta or exclude the polynomial from the orbit.
