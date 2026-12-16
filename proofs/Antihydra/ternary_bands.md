# Short progressions of ternary character families

This modifies [the central-value families](ternary_families.md). Every family there shares the same possible contribution from $x_N$. Counting this term multiple times cannot establish independence. Here I use a finite Dirichlet polynomial with a smooth weight, equivalent by Mellin inversion to integrating central-line values. It gives an exact local counting problem, a range free of competing twists, and a test on any one of many short progressions. The needed pointwise bound is open.

## Definitions and result

Write $H(x)=\lfloor3x/2\rfloor$, $x_i=H^i(8)$, $E_i$ for the even count before $i$, $\beta=3/2$, $X=\beta^N$. Fix $N=3k+1\ge1000$. Put
$$
 L=\lceil .60N\rceil,\quad h=N-L,\quad j=\lfloor N/2\rfloor,\quad
 P=3^j,\quad Q=3^{N-j},\quad q=PQ,\quad W=3^{L-j}.
$$
Use binary words agreeing with the first $L$ parities of 8, ending with a one and containing $k$ zeros. Write
$$
 R_b=-2^{-N}\sum_{i<N} b_i 2^i3^{N-1-i}\pmod q,\quad
 C_\chi=\sum_b\overline{\chi(R_b)},\quad
 A_\chi=\sum_{n\ge1}\psi(n/X)\chi(n).
$$
Take a fixed smooth $0\le\psi\le1$ supported in $(7,8)$, equal to one on $[7.7,7.91]$. For example convolve the indicator of $[7.65,7.96]$ with a smooth probability density supported in $[-.02,.02]$. Since $x_4=40$, $39/\beta^4<x_N/X\le40/\beta^4$, within the plateau.

Let $g_s=1+Q(2^{-h}s\bmod P)$ for $s\bmod P$. These form an additive parametrization of a multiplicative subgroup because $P\mid Q$. Set $e(y)=\exp(2\pi i y)$. Group the characters modulo $q$ by $\chi(g_s)=e(cs/P)$ and define
$$
 F_c(u)=\frac1{\varphi(Q)}\sum_{\chi\ {\rm in\ group}\ c}
       \chi(u) C_\chi A_\chi .
$$
Each group has $\varphi(Q)$ terms and $3\nmid c$ gives primitive characters. For any center $c_0\bmod P$ and any integer $D$ prime to 3 with
$$
 1\le D\le X/(2Z),\qquad Z=2\beta^L/W,
$$
take $Y_1,\ldots,Y_N$ independent uniform on $\{0,\ldots,K-1\}$ with $K=\lceil96X\rceil$. Use **deterministic** weights from the distribution of $c=c_0+D\sum_iY_i\bmod P$ conditioned on $3\nmid c$. Denote this weighted average of $F_c(u)$ by $B_{c_0,D}(u)$.

Write $I_N=\mathbf1_{\{E_N=k,\ x_{N-1}\ {\rm odd}\}}$. Then unconditionally,
$$
 \boxed{\big|B_{c_0,D}(1)-I_N\big|<2^{-N}.} \tag{1}
$$
Thus one may choose **any** eligible progression for each horizon and seek $\Re B_{c_0,D}(1)<1/2$. This would settle survival together with [the finite check](check.py), since a first failure forces $I_N=1$. The weights use at most $N(K-1)+1$ groups, a fraction $2^{-.20751\ldots N+o(N)}$ of all groups. For $D=1$ there are $2^{.20751\ldots N+o(N)}$ disjoint choices of consecutive bands. This count alone gives no independence.

## Exact local correspondence

Define the full sum $S(u)=P^{-1}\sum_c F_c(u)$. By [finite character orthogonality](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf), $S(g_s)$ counts pairs $(n,b)$ with $g_s n=R_b\bmod q$, weighted by $\psi(n/X)$. The last bit gives $R_b\equiv1\bmod3$. Write $v=x_L+Wz$. There is the following equivalent description.
* Iterate $v$ for $h$ steps. Require exactly $k-E_L$ even inputs and last input odd. Retain $n=H^h(v)$ in $(7X,8X)$.
* Give this integer $z$ label $s=-z/n\bmod P$ and weight $\psi(n/X)$.

Indeed let $D_h$ be the sum $\sum_{i<h} b_{L+i}2^i3^{h-1-i}$. The prescribed prefix gives $2^h R_b\equiv 3^h x_L-D_h\bmod q$. Reducing the required congruence modulo $3^h$ allows reversing $n$ integrally via $(2y+b_i)/3$ over the suffix. For the resulting $v$ we have
$$
 2^h n+D_h=3^h v,\qquad 3^h(v-x_L)+Qsn\equiv0\bmod q.
$$
These give the description in both directions.

There is at most one retained $z$ per label. First $\beta^h(v-1)<n\le\beta^h v$ gives $|z|\le Z$. A collision implies $P\mid zn'-z'n$ and $|zn'-z'n|\le16ZX<P$. The last inequality reduces to $32X<2^L$, which holds since $\log_2\beta<.585$. Write $n/\beta^h=v-f$ with $0\le f<1$, likewise for the second point. Equality would give $x_L|z-z'|\le |z|+|z'|\le4\beta^L/W<x_L$ since $x_L>7\beta^L$. Thus $z=z'$. In particular $S(1)=I_N$, and the support on this subgroup has size at most $2Z+1$.

## Exact extraction on a more widely spaced progression

There is also an exact, sparser average if the step need not be a unit. Let $U$ be the smallest power of 3 strictly exceeding $Z$. For **any** $3\nmid c_0$,
$$
 \frac1U\sum_{i=0}^{U-1}F_{c_0+iP/U}(1)= I_N . \tag{3}
$$
In fact $U<P$ and this filters the labels to $U\mid s$, hence $U\mid z$ by the label identity. Only zero remains. This uses $2^{.19248\ldots N+O(1)}$ primitive groups per progression and partitions the primitive groups into $2^{.60N+O(1)}$ such progressions. This is a subgroup average, whereas (1) permits consecutive frequencies.

## Gaps and the shorter sum

If $S(g_s)\ne0$ with $s\ne0$, then
$$
 \operatorname{dist}(Ds,(P/3)\mathbb Z)\ge P/(48X). \tag{2}
$$
Otherwise write $Ds=t\bmod P/3$ with $|t|<P/(48X)$. Now $tn+Dz$ is divisible by $P/3$ and has absolute value below $P/6+X/2<P/3$. Hence it vanishes. If $t\ne0$ this contradicts $n>7X$ and $|Dz|\le X/2$. If $t=0$ then $z=0$, yielding $s=0$ as well. In particular the result concerns all three potential aliases at once.

Fourier inversion gives $F_c(1)=\sum_s S(g_s)e(-cs/P)$. In the unconditioned average the multiplier at $s$ has absolute value
$$
 \left|K^{-1}\sum_{i<K}e(-Dsi/P)\right|^N
 \le \min\big(1,(2K\|Ds/P\|)^{-1}\big)^N
$$
with $\|\cdot\|$ distance to the nearest integer. To restrict to primitive groups insert $1-\tfrac13\sum_{\ell=0}^2 e(\ell c/3)$. This also evaluates the multiplier at $s\pm P/3$. All three are bounded by $4^{-N}$ by (2) and $3\nmid D$. Conditioning divides by a probability at least $1/2$ since already the last draw has that lower bound. The multiplier at zero after conditioning is exactly one. The total error is at most $4P4^{-N}<2^{-N}$.

## How sparse are the competing labels?

Even without restrictions on word counts, the support fraction is $O(Z/P)=O(2^{-L})$. A further saving follows from [the signed projection estimate](projection.md) under its stated hypotheses. This part is independent of (1). Assume survival through $L$. The retained trajectories from $v$ have a local deficit at length $h$ since $3(k-E_L)\le h-1$. Split the $z$ range into nonnegative and negative pieces, padding each to length $2^d$ where $d=\lceil\log_2(Z+1)\rceil$. The underlying starts are positive after restricting to the actual range, and we can take two consecutive blocks centered on $z=0$ since $W2^d<7\beta^L$ for large $N$.

For each block the starting points are $v_0+3^{L-j}a$ with $0\le a<2^d$. This is exactly the arithmetic input after the fixed prefix in the local projection proof. That proof only uses the progression at this stage. In detail the free parity map is bijective since the step is odd, and differences of collisions satisfy $3^{L-j+d}\Delta a\equiv D_d(c)\bmod2^{d+r'}$ for each additional length $r'$. These are the quantities used there. Here $d=(.60\log_2\beta-.10\log_2 3)N+O(1)=.19248\ldots N+O(1)$ and $h/d\to2.078\ldots<2.365$. Hence that calculation bounds the number of retained labels by $2^{1+d-10^{-19}d}$ for large $N$. Since $(L-j)/d$ is bounded, its classical Subspace Theorem version suffices. This gives no exclusion of $z=0$.

## Mean squares over all unit twists

Suppose the prescribed prefix survives. Put $M=\#\{b\}\le2^{H_0h}$, $H_0=\log_2 3-2/3$ by the binomial bound. The weights $p_c$ in (1) have $\sum p_c^2\le2/K$ since the last draw has distinct outcomes before conditioning. All $R_b$ are distinct modulo $Q$ by reversing the last $N-j$ bits. Also $8X<Q$. Thus within each family
$$
 \sum_\chi |C_\chi|^2=\varphi(Q)M,\qquad
 \sum_\chi |A_\chi|^2\le\varphi(Q)(X+1).
$$
Orthogonality over $u$ and $|C_\chi|\le M$ give the unconditional estimate
$$
 \mathbb E_u^\times |B_{c_0,D}(u)|^2\le
 \frac{2M^2(X+1)}{K\varphi(Q)}
 \le 2^{-.05784\ldots N+O(1)} .
$$
Assume [Dirichlet GRH as reported by OpenAI](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L223-L245), without an independent audit. By Mellin inversion
$$
 A_\chi=\frac1{2\pi}\int_{\mathbb R}
  \widetilde\psi(1/2+it) X^{1/2+it}L(1/2+it,\chi)\,dt,
 \quad \widetilde\psi(s)=\int_0^\infty\psi(y)y^{s-1}\,dy .
$$
The shift from real part 2 uses nonprincipal characters, rapid decay by integration by parts and polynomial growth of the Dirichlet series in the strip by partial summation. [Chandee, Corollary 1.1](https://arxiv.org/pdf/0906.4177#page=3) for the translated primitive $L$-function gives $|L(1/2+it,\chi)|\ll_\epsilon (q(2+|t|))^\epsilon$. Thus $|A_\chi|\le\sqrt X q^{o(1)}$ uniformly. Using the other family identity gives
$$
 \mathbb E_u^\times |B_{c_0,D}(u)|^2\le
 \frac{2MX q^{o(1)}}{K\varphi(Q)}
 \le 2^{-.42516\ldots N+o(N)}.
$$
For the exact progression (3), $\sum p_c^2=1/U$ in place of $2/K$. Thus its GRH second moment is at most $MXq^{o(1)}/(U\varphi(Q))\le2^{-.03268\ldots N+o(N)}$ since $U\varphi(Q)\asymp X2^{.40N}$. These estimates apply uniformly to a progression fixed before drawing $u$. Neither bound controls $u=1$. At that twist the label $z=0$ is precisely the unresolved contribution.

[Computational checks](check_ternary_bands.py) compare the Fourier sums against iterated integer trajectories at lengths 10 and 13 using the indicator of the full open interval. Some other starts and corresponding translated intervals supply positive controls. The additional stress tests relax the suffix count to half the length to exercise more labels. These small examples check the arithmetic only, with no inference of survival beyond the tested range.
