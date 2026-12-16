# A uniform exclusion through endpoint degree nine

This argument supersedes the degree-six candidate in [the deficit calculation](deficit.md). The asymptotic statement uses only the classical [p-adic Subspace Theorem, Theorem 1.1 in Evertse's notes](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1). The explicit cutoff uses [Theorem A of the reported December effective abc manuscript](https://raw.githubusercontent.com/openai/math/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L120-L131), which I have not independently audited. No Vojta or higher abc assumption is needed for the asymptotic result.

## Statement

Write $a=2/3$, $b=\log_2 3$, $\alpha=b-1$, $d_0=7$, $2d_{l+1}=3d_l+w_l$, $w_l=d_l\bmod 2$, $U_l=a^l d_l$. Consider $0<i<j<N$ with $w_i=w_j=1$. Set
$$
 X=U_i,\quad Y=U_j,\quad Z=U_N,\quad t=Y/X,\quad u=Z/Y,\quad p=j-i.
$$
Take a rational polynomial $g$ of degree at most nine, possibly changing at each sample. Let $L\ge64$ be an integer such that a common positive denominator and all integer numerators of coefficients in both $g(T)$ and $g(1+T)-1$ have absolute value at most $2^L$. Use the same denominator throughout. Require
$$
 i\ge 100000L,\qquad p\ge10L.
$$
For all sufficiently large $i$, uniformly in these choices, **$u=g(t)$ is impossible with at most one exception to the list of formulas**:
$$
 g(T)=36T^7-63T^8+28T^9. \tag{1}
$$
In particular there is no such formula of degree at most eight, or equivalently endpoint degree $H=\deg(Tg(T))\le9$. For fixed $g$, this excludes all sequences with $i,j-i\to\infty$ except possibly (1). Nothing asserts that (1) occurs. With the reported effective abc theorem it suffices additionally that
$$
 i>2\operatorname{tow}_5(10^{15}\cdot1001),\qquad
 \operatorname{tow}_0(x)=x,\quad \operatorname{tow}_{h+1}(x)=2^{\operatorname{tow}_h(x)}.
$$
This is far beyond computational reach.

## 1. Orbit sizes at three places

Assume equality. Let $I,J,K$ be one plus the last one before $i,j,N$, so the reduced denominators of $X,Y,Z$ are $3^I,3^J,3^K$. This follows by the unique last nonzero digit in the geometric sum for $U$. We have $I\le i<J\le j<K\le N$. The orbit gives
$$
 a^i/24\le t-1\le a^i/7,\qquad a^j/24\le u-1\le a^j/7.
$$
Indeed $7\le U_l<8$ and a block starting at a one contributes between $a^l/3$ and $a^l$.

A nonzero constant term of $g(1+T)-1$ would have magnitude at least $2^{-L}$ and dominate the rest at $T=t-1$, contradicting the second bound. The identically zero polynomial here is also impossible. Let $s$ be the first nonzero exponent. The leading term has magnitude between $2^{-L}(t-1)^s$ and $2^L(t-1)^s$ and the tail is less than half the lower bound by a geometric series. Thus $|j-si|\le4L$ using $s\le9$ and $L\ge64$. Hence $s\ge2$.

Write $f(T)=Tg(T)$, $H=\deg f$, $m=\operatorname{ord}_0 f$, and $c$ for its leading coefficient. Then $1\le m\le H-s+1$ by counting zeros of $g'$ at 1 and, if $m\ge2$, at 0. Put $D=J-I$. The numerator of $Y$ is a multiple of $2^j$, so $bD\ge j-3-bi$, and in particular $D>2L$. Since $v_2(t)=p$, $v_3(t)=-D$, the first and last nonzero terms of $f$ dominate at 2 and 3 respectively. Therefore
$$
 K=I+HD-v_3(c),\qquad
 K\le N\le v_2(Z)\le i+mp+L. \tag{2}
$$

## 2. The small cofactors in the approximation to one

In reduced form write
$$
 t=A/B=2^p M/(3^D Q),\qquad \delta=\log_2 Q,
$$
where $M,Q$ are positive and prime to 6. We claim
$$
 H\delta\le bI-i+3+(H+1)L. \tag{3}
$$
For a prime $l\mid Q$ put $e=v_l(Q)$ and let $z$ be the valuation of the integer numerator of the leading coefficient in the common presentation. If $e>z$ the highest term dominates and $Z=Xf(t)$ is integral at $l$, so $He\le v_l(X)+z$. Otherwise $He\le Hz$. Sum using $\log_2|\mathrm{num}_{\rm common}(c)|\le L$ and the fact that the numerator of $X$ is less than $8\cdot3^I$ and divisible by $2^i$. This proves (3).

At infinity take the forms $A,A-B$ and at both 2 and 3 take $A,B$. The product of all six absolute values is exactly
$$
 \Pi=\frac{A(A-B)}{2^p3^D}=MQ(t-1).
$$
Using (2), (3), $I\le i$, $\log_2 t<1$ and the real estimate,
$$
\begin{aligned}
 \log_2\Pi &\le bD+2\delta-p-\alpha i+1\\
 &\le \frac{bm p+2\alpha i}{H}-p-\alpha i+10L\\
 &\le -\gamma i+16L,\\
 \gamma&=(s-1)(1-bm/H)+\alpha(1-2/H).
\end{aligned}
$$
In the second line the combined $I$ term before bounding is $+bI/H$. Retaining the sign is important. The third line uses $|1-bm/H|\le1$.

## 3. Exclusion and effectivity

For $2\le H\le10$ the margin exceeds $.04$ in every allowed case except $(H,s,m)=(9,3,7),(10,3,8)$. The [exact checker](check_ratio_exclusion.py) verifies this using $1.5849<b<1.5850$. Thus in every positive case $\Pi<2^{-.039i}$. Also $\log_2 A=bD+\delta+\log_2 t<20i$ by (2), (3) and $p\le8i+4L$. Consequently $\Pi<A^{-1/1000}$. The p-adic Subspace Theorem places these primitive pairs on finitely many rational lines. All three pairs of forms are fixed and independent at their respective places, even for changing $g$. Since $1<t\le1+a^i/7$, no fixed line can recur for unbounded $i$.

For the effective version use the coprime positive triple $B+(A-B)=A$. Its radical is at most $6MQ(A-B)\le6A\Pi$. For $i\ge100000L$, $(1+1/1000)(.039i-\log_2 6)>.001\log_2 A$, so the radical to power $1.001$ is strictly below $A$. Effective abc would imply $A\le\operatorname{tow}_6(10^{15}\cdot1001)$. But $\log_2 A\ge p\ge i-4L>i/2$, proving the stated cutoff.

## 4. The last two polynomials

In both exceptional cases the zeros accounted for exhaust $g'$, so $g'$ is proportional to $T^{m-2}(T-1)^2$. Since $g(0)=0$, $g(1)=1$, the possibilities are
$$
 28T^6-48T^7+21T^8,\qquad 36T^7-63T^8+28T^9.
$$
For the first, write $S_I=2a^{-I}X=2d_I$ and similarly for $J,K$. All are 1 modulo 3 since the preceding input was a one. Substituting $t=a^{-D}S_J/S_I$ into $Z=Xf(t)$ and using $K=I+9D-1$ gives
$$
 S_K\equiv 21a\, S_J^9 S_I^{-8}\equiv 2\pmod3,
$$
a contradiction. The lower terms vanish modulo 3 since $D>2L$. For the other polynomial the leading coefficient is 28, which passes this congruence.

## Scope and checks

For arbitrary fixed degrees the same asymptotic proof works whenever $\gamma>0$ (with size constants changed as needed). In particular if $s=2$, $m\le H-1$ gives $\gamma\ge(2-b)/H>0$. Thus every fixed polynomial with quadratic contact at 1 is excluded. The checker verifies 163 positive margins, both exceptional normalizations, and 4,756 exact orbit pairs including the corrected finite seed term in the [earlier suffix identity](deficit.md). These tests do not verify the external theorems or give an all-horizon check.

The ratio result concerns an orbit lying on particular algebraic surfaces. It leaves the polynomial (1), higher degrees, more general exceptional varieties, and the required estimates for growing numbers of blocks open.

## What degree ten would require of the actual orbit

For (1) we have $j=3i+O(1)$, $K=I+10D$, and $n_*=v_2(Z)=i+8p+2$ eventually. Set $r=n_*-K\ge0$, the number of consecutive zeros starting at $K$ before the next one. Here $U_K=Z$, so $r=v_2(d_K)$. The fixed three pairs of linear forms in section 2 always give $\log_2\Pi\ge-o(i)$ along such samples. Substituting the exact value of $D$ before bounding $I$ yields
$$
 b(i-I)+20\delta\ge (10-6b)i+br-o(i). \tag{4}
$$
Indeed $10(p+\alpha i)-8bp=(10-6b)i+O(1)$ when $p=2i+O(1)$. The first term on the left comes from a zero run ending at $i$.

There is a divisibility interpretation requiring no factorization. Since the leading coefficient is 28 and all coefficients are integral, at each $l>3$ dividing $Q$ we have $10v_l(Q)\le v_l(X)+v_l(28)$. At $l=7$ the next term has coefficient $-63$ divisible by 7, so the leading term still strictly dominates for every positive pole order. Thus
$$
 3^{i-I} Q^{10}\mid 7d_i .
$$
Here $v_3(d_i)=i-I$ since $3\nmid d_I$. With $\rho(d_i)$ the product of its distinct primes above 3, this forces
$$
 \log_2\frac{d_i}{\rho(d_i)}
 \ge b(i-I)+9\delta-O(1)
 \ge \frac9{20}\big((10-6b)i+br\big)-o(i)
 > .22i
$$
eventually. In particular, the unproved degree-ten formula would require a large loss in the radical of an actual orbit value. Equation (4) also implies that either $i-I\ge .15i$ or $Q>2^{.012i}$ for sufficiently large samples. These restrictions do not exclude rare occurrences.
