# Separation of two Antihydra orbits at a fixed starting pair

Research draft. This strengthens the [previous sparse-interval count](counting.md) by using the exceptional subspace in the **interval** version of the quantitative Subspace Theorem. It is independent of the recent GRH and abc reports. A separate effective abc application is at the end. I have not checked priority.

Write $H(x)=\lfloor3x/2\rfloor$, $e_i(x)=H^i(x)\bmod2$, and
$$
 D_N(x,y)=\#\{0\le i<N:e_i(x)\ne e_i(y)\}.
$$
For every fixed pair of distinct nonnegative integers I obtain
$$
 \liminf_{N\to\infty}\frac{D_N(x,y)}{\ln N\,\ln\ln N}\ge
 \frac1{\ln(1.732)\,\ln(4\cdot9^9/8^8)}>0.402. \tag{1}
$$
Natural logs are used in this limit. Taking $x=8,y=1$, since $H(1)=1$, this is a lower bound on the number of **even** terms of the actual orbit of 8. Taking $y=0$ instead counts odd terms. Taking $x=12,y=8$ counts changes between consecutive parities. This gives no positive-density lower bound. Non-halting still requires $D_N(8,1)\ge N/3$ for every $N$.

## A scale-uniform bound

Take any increasing sequence of positive integer window lengths $T_j$ with $T_{j+1}/T_j\ge1.5$. Call a scale bad at level $K$ if there exists a pair $u>v\ge0$, possibly different at every scale, with
$$
 3(u-v)\le2^{0.8T_j},\qquad D_{T_j}(u,v)\le K.
$$
The number of bad scales is
$$
 \ll (K+2)^{16}\left(4\cdot9^9/8^8\right)^K. \tag{2}
$$
In particular this bound is uniform over the possible starting pairs. The locations of the exceptional scales are not computed by this argument.

### Constructing the vector

Let $T=T_j$, $d=u-v$, $a=2/3$, and let $r_1<\dots<r_k<T$ be the disagreement positions. For suitable signs $s_i=\pm1$,
$$
 3d+\sum_i s_i a^{r_i}=3a^T\big(H^T(u)-H^T(v)\big).
$$
This follows by telescoping the difference of the two affine rules, with $s_i=e_{r_i}(v)-e_{r_i}(u)$. In particular $k=0$ is impossible at a bad scale because it would force $2^T\mid d$. Set $n=k+1$ and $X=(3d,s_1a^{r_1},\ldots,s_ka^{r_k})$.

No nonempty subsum of the coordinates vanishes. A subsum containing $3d$ is positive because the sum of all available absolute powers is strictly less than 3. Otherwise the term of least exponent has uniquely smallest 2-adic valuation. This observation allows the use of [Evertse and Ferretti, Theorem 1.2 and (1.7), p. 516](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4), in which the single exceptional proper space is defined by vanishing subsums.

### A finite family of weights

Work over the rationals with places infinity, 2 and 3. At infinity and 3 use the coordinate forms. At 2 use the sum of all coordinates in place of the first coordinate and leave the others unchanged. These are independent at each place and satisfy (1.6) of the cited theorem. Set $b=\log_2 3$, $\alpha=b-1$, and $p_i=\lfloor8n r_i/T\rfloor/(8n)$.

The following entries $l_{iv}$ bound the base-two logarithm of the absolute value of each local form divided by $T$.

| Form index | Infinity | 2 | 3 |
|---|---:|---:|---:|
| 0 | $0.8$ | $-1$ | $0$ |
| $i>0$ | $-\alpha p_i$ | $-p_i$ | $b(p_i+1/(8n))$ |

In row 0 the 2-adic bound uses the telescoping formula. In every other row $b=1+\alpha$ makes the sum exactly $b/(8n)$. Put $S=\sum_{i,v}l_{iv}$. Then
$$
 -0.2\le S\le-0.2+b/8<-0.0018.
$$
For $\bar l_v$ the column average take $c_{iv}=(l_{iv}-\bar l_v)/4$, $Q=2^{4T}$, $\delta=1/(3200n)$. The weights have column sum zero and the sum of column maxima is at most $(0.8+b+0.2/n)/4<1$. The twisted height of the paper satisfies
$$
 H_Q(X)=\prod_{v\in\{\infty,2,3\}}\max_i |L_i^{(v)}(X)|_v Q^{-c_{iv}}
 \prod_{v\notin\{\infty,2,3\}}\|X\|_v
 \le 2^{TS/n}<Q^{-\delta}.
$$
The outside factors are all one because there is at least one signed power of $2/3$ and the other coordinates are integral there.

### Counting exceptional scales

For each fixed grid the theorem covers the eligible $Q$ by $[1,n^{1/\delta})$ and at most
$$
 O\big(4^n n^{10}\delta^{-2}\ln(6n/\delta)\big)
$$
intervals $[Q_i,Q_i^{\omega})$ with $\omega=\delta^{-1}\ln(6n)$. The exceptional subspace never contains $X$, as proved above. Passing to $\log_2 Q=4T$ shows that each interval contains only $O(\ln(n+1))$ scales. The small initial range also contains $O(\ln(n+1))$ scales.

The nondecreasing list of $k=n-1$ grid indices draws from $8n$ possible integers. There are at most $\binom{9n}{n}\le(9^9/8^8)^n$ such lists by the binomial theorem. There is no extra sign factor because the linear forms, weights and the exclusion of zero subsums work simultaneously for all signs. Summing over $1\le k\le K$ proves (2).

## Returning to the same pair

Fix $x>y$ and put $t_0=1$, $T_j=\lceil0.732t_j\rceil$, $t_{j+1}=t_j+T_j$. Discard finitely many early indices so that successive lengths have ratio at least $1.5$. Since $H$ is strictly increasing,
$$
 1\le H^{t_j}(x)-H^{t_j}(y)\le(3/2)^{t_j}(x-y+1).
$$
This follows from the one-step inequality $d'\le(3d+1)/2$. The encoded height condition now holds eventually, since $0.8\cdot0.732>\log_2(3/2)$. The complete blocks before $N$ number $J=\ln N/\ln(1.732)+O(1)$, by summing the bounded rounding errors after rescaling the recurrence for $t_j$.

Write $C=4\cdot9^9/8^8$. For any fixed $0<\epsilon<1$, take $K=\lfloor(1-\epsilon)\ln J/\ln C\rfloor$. Equation (2) bounds the bad scales by $O((\ln J)^{16}J^{1-\epsilon})=o(J)$. The other disjoint blocks have more than $K$ disagreements each. Sum them and let $\epsilon$ decrease to zero to obtain (1).

## A computable bound in the one-disagreement case

Here the [reported effective abc theorem, Theorem A](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L128-L137) supplies a numerical height cutoff rather than a count of scales. Assume that result. For $k=1$ the valuation in the displayed identity forces $d=2^r v$ with $v$ odd, where $r=r_1$. Consequently
$$
 3^{r+1}v\pm1=2^{T-r}w
$$
for a positive integer $w$. The largest term $C_0$ in this coprime triple is at most $2\cdot3^{r+1}v$ and at least $2^{T-r}$. Its radical is at most $6vw\le6C_0 d/2^T$. If $3d\le2^{0.8T}$, then $r\le0.8T$, $\log_2 C_0\le 2T+1$ and the radical ratio is at most $2^{1-0.2T}$. With $\epsilon=1/20$, the radical alternative of Theorem A is impossible for $T\ge32$. Its remaining alternative yields $2^{T/5}\le C_0\le\operatorname{tow}_6(21\cdot10^{15})$, where $\operatorname{tow}_0(z)=z$ and $\operatorname{tow}_{j+1}(z)=2^{\operatorname{tow}_j(z)}$. Thus there is a uniform computable cutoff for this case, far beyond practical use.

## Limits of the method

A word with one third even positions distributed irregularly need have no sparse blocks of these lengths. The proof counts scales where even the **best** starting pair has a small absolute number of disagreements, and does not control a number proportional to window length. This is why it strengthens the fixed-orbit result but leaves the one-third requirement unresolved.
