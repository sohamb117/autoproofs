# A lower bound on the progression length for the first-hit test

The [sparse trace](sparse_trace.md) uses the cyclic index $x$ defined by $d=7\cdot33^x\bmod 2^n$, $n=13+3k$, $m=n-5$, $Q=2^m$. Write $A_n$ for the indices that first fail at $n$. Put
$$
 H=\log_2 3-2/3,\qquad \alpha=H/2-1/4,\qquad \lambda=H-3/4.
$$
This note uses multiplicative characters **of the index $x$ itself** as well as the original characters of $d$. All the estimates are elementary. They restrict the method of proof and do not settle the orbit.

## Results

For an odd step $u$ take any positive integer length $D$ and put
$$
 B_n(D,u)=\sum_{x\in A_n}K_D(ux/Q),\qquad
 K_D(y)=\left|D^{-1}\sum_{a=0}^{D-1}e^{2\pi iay}\right|^2 .
$$
Denote by $R_n$ the same sum omitting $x=0$. The following bounds apply to the triangular progression of signed correlations irrespective of the survival of seven.

* For $m\ge10^6$, except for a fraction at most $2^{-.019m}$ of odd steps, **simultaneously for all** $D\le2^{.60m}$ one has $R_n(D,u)>2^{.067m}$.
* For any fixed $0<\epsilon<\lambda$, almost every odd 2-adic step has exponentially growing $R_n(D,u)$ at every sufficiently large admissible horizon, uniformly for $D\le2^{(H-1/4-\epsilon)m}$. Here $H-1/4=.6682958\ldots$.
* For every odd step, including exceptional steps, $R_n(D,u)=(1+o(1))|A_n|/D$ uniformly for $D\le2^{(\alpha-\epsilon)m}$ with fixed $0<\epsilon<\alpha$.
* In mean over odd steps the threshold for bounded **total** interference at the entropy exponent can also be made precise. For $D_m$ a power of two asymptotic up to constant factors to $2^{Hm}/m^p$ for a fixed real $p$, the sum of the means is finite exactly when $p<1/2$.

The first two estimates use just the other starts with odd index. None of the exceptional-set conclusions excludes a specially constructed sequence of steps. The progression in the earlier positive reduction has exponent $H$, outside these lower bounds.

## The second use of characters

Let $A^*=A_n\cap(\mathbb Z/Q)^\times$, $M^*=|A^*|$. The sixth bit of seven is one. Odd indices flip it to zero, so they start at height seven with $m-1$ steps left. Consequently
$$
 M^*=\frac7{m-1}\binom{m-1}{k}
 =\frac{7(m+4)}{12(m-1)}|A_n|
 \ge \frac{2^{Hm}}{32m^2}.
$$
For the last inequality use the binomial law with $m-1$ trials and parameter $1/3$. Its mode $k+2$ has probability at least $1/m$, and each of the two downward ratios is at least $1/4$. The last ratio bound follows from $2(k+1)/(2k+7)\ge1/4$.

Let $\mu$ be uniform probability on $A^*$, and $p_j$ its projection modulo $2^j$. Then
$$
 \max p_j\le 32m^2\,2^{-Hj}.
$$
Fixing $x\bmod2^j$ fixes the first $5+j$ parities. A live prefix of height $h$ can end in zero in the remaining $m-j$ bits only with $(m-j-h)/3$ ones. There are at most $2^{H(m-j)}$ such strings by the tilted probability bound. For $j=m$ use one possible completion.

For $\chi$ primitive at $2^j$, $3\le j\le m$, write $\widehat\mu(\chi)=\mathbb E_\mu\overline{\chi(x)}$. We claim
$$
 |\widehat\mu(\chi)|\le16m^{3/2}2^{-\alpha j}. \tag{1}
$$
Split at $s=\lceil j/2\rceil$, $r=j-s$. For a parity prefix of length $5+s$ let $d$ be its inverse sum modulo $2^{5+j}$, with index $x$ odd. Appending the next $r$ bits with inverse sum $v$ changes $d$ to $d+2^{5+s}3^{-5-s}v$. Put $b=(33^{2^s}-1)/2^{5+s}$, odd. The new index satisfies
$$
 x'\equiv x\left(1+2^s (bdx)^{-1}3^{-5-s}v\right)\pmod {2^j}.
$$
Indeed expand $(1+2^{5+s}b)^z$ modulo $2^{5+j}$ and solve for the index increment $2^s z$. The row parameter $xd=7x33^x$ preserves 2-adic distances. In the difference for distinct indices $x,y$, the term $(x-y)33^x$ has strictly smaller valuation than $y(33^x-33^y)$. Thus each row frequency modulo $2^r$ occurs at most $2^{s-r}$ times. On $1+2^s z$ a primitive character is an additive character of odd frequency in $z\bmod2^r$ by multiplication and primitivity.

Group prefixes by their height at the split. In each group all live rows have the same weights as functions of the next $r$ bits, since feasibility and the number of completions depend only on that height and the new bits. The matrix of character values after removing unit row factors is a submatrix of the length $2^r$ Fourier matrix with the indicated row multiplicities. Its operator norm is at most $2^{s/2}$. Applying the matrix bound to a row vector of ones and the column of probabilities gives $2^{s/2}$ times the square root of the squared probability mass in this group. Cauchy over at most $3m$ heights gives
$$
 |\widehat\mu(\chi)|\le2^{s/2}\sqrt{3m\max p_j},
$$
proving (1). In particular by Parseval,
$$
 \left(\sum_{\operatorname{cond}(\chi)=2^j}|\widehat\mu(\chi)|^4\right)^{1/2}
 \le100 m^{5/2}2^{-\lambda j}. \tag{2}
$$
Indeed the sum of squares is at most $2^{j-1}\max p_j$.

## Intersecting an ordinary interval by odd dilation

Let $L=2^a$ with $2\le a<m$, $I=\{1,3,\ldots,L-1\}$, $\nu$ uniform on $I$. For a uniform odd $u$ put $Z(u)=|uA^*\cap I|$. Its mean is $M^*L/Q$. Multiplicative orthogonality gives the relative variance
$$
 V=\frac{\operatorname{Var} Z}{(\mathbb E Z)^2}
 =\sum_{\chi\ne1}|\widehat\mu(\chi)|^2|\widehat\nu(\chi)|^2 .
$$
All conductor levels $j\le a$ vanish since the interval is a complete set of odd classes with equal multiplicities there. Put $T=\max_{z\le L^2}\tau_{\rm div}(z)$ with $\tau_{\rm div}$ counting positive divisors of positive integers. For $j>a$,
$$
 \sum_{\operatorname{cond}(\chi)\mid2^j}|\widehat\nu(\chi)|^4
 \le 2T(1+2^j/L^2).
$$
Indeed for each first ordered pair in $I^2$ there are at most $1+L^2/2^j$ possible integer products congruent to its product, each with at most $T$ factorizations. Multiply the collision probability by $2^{j-1}$. Using (2) on each level yields
$$
 \boxed{ V\le 1000m^4\sqrt T\left(2^{-\lambda a}+2^{(1/2-\lambda)m-a}\right). } \tag{3}
$$
Here we used the largest term of each geometric sum times $m$.

For fixed $\epsilon$ choose $a=\lfloor(5/4-H+\epsilon)m\rfloor-1$. Then $DL/Q\le1/2$ in the second result. For every fixed $\delta>0$, primes above $2^{1/\delta}$ contribute at most $L^{2\delta}$ to $T$ since $e+1\le2^e$, while the finitely many others cost at most a fixed power of $2m+1$. Hence $T=2^{o(m)}$. Both terms of (3) decay exponentially after this factor. The fraction with $Z<\mathbb E Z/2$ is at most $4V$, summable over horizons. Almost every compatible step therefore avoids these exceptions eventually, by the union bound on the tail. For each hit in $I$ the kernel is at least $4/\pi^2$ by the sine quotient, so $R_n\ge(2/\pi^2)M^*L/Q$ outside the exceptions.

For the explicit result take $a=\lfloor .4m\rfloor-1$. The divisor bound with $\delta=.1$ gives $T\le2^{.08m}(m+1)^{512}<2^{.091m}$ for $m\ge10^6$ by counting possible small odd primes and 2. Since $\lambda>.168$, (3) gives $V<2^{-.02m}$ and $4V\le2^{-.019m}$. The preceding kernel bound and the lower bound for $M^*$ give $R_n>2^{.067m}$. These estimates use that $\log_2(m+1)/m$ decreases with $m$.

## Uniform short progressions and the mean threshold

For this part return to **all** indices, with uniform measure $\sigma$ on $A_n$. Its additive transform at frequency $v$ of order $2^j$ satisfies
$$
 |\widehat\sigma(v)|\le 16m^{3/2}2^{-\alpha j}
$$
for $j\ge3$. The proof of (1) works directly. The index increment is now $2^s (bd)^{-1}3^{-5-s}v'$ for suffix residue $v'$, so the row parameter is just $d$, a permutation up to the multiplicity $2^{s-r}$. The formula allows even indices too. At most $2D/2^l$ nonzero frequencies $ub$ with $|b|<D$ have $v_2(b)=l$. In the kernel expansion the relative error from the constant term is at most
$$
 32m^{3/2}D\,2^{-\alpha m}\sum_{l\ge0}2^{-(1-\alpha)l}=o(1)
$$
in the uniform range claimed. Subtracting the possible unit term has negligible relative effect.

Finally, if $D$ is a power of two strictly below $Q$, every odd index contributes exactly $1/D$ on average over $u$, and each other nonzero index contributes at most $1/D$ by odd orthogonality. Thus $M^*/D\le \mathbb E R_n\le |A_n|/D$. The forest count is $\Theta(2^{Hm}m^{-3/2})$ by Stirling, proving the threshold in mean. This last divergence in mean alone would not imply almost sure divergence.

[The checks](check_step_variance.py) test the logarithmic linearization and row counts through $j=16$, the variance and fourth moment identities through $n=22$, and the numerical margins. The finite data are far below the asymptotic regime.

## Shortening the positive test

There is a corresponding constructive improvement. Let $b_m=\lceil\log_2 m\rceil$ and use
$$
 D_m=\min\left(2^m,\ 2^{\lceil Hm\rceil-\lfloor(\log_2 m)/2\rfloor+2\lceil\log_2 b_m\rceil+7}\right).
$$
These are computable by integer powers (use $3^{3m}$ for the entropy rounding). The asymptotic length is $O(2^{Hm}(\log m)^2/\sqrt m)$. When the cap is active $R_n=0$. Otherwise $M_n/D_m\le 3/(128m b_m^2)$ by the forest and atom bounds in the sparse trace. For each $b\ge3$, the sum of $1/m$ over $2^{b-1}<m\le2^b$ is at most one. Therefore the sum of these errors is at most $3/256$ by comparison of the sum of $b^{-2}$ with the integral from 2 to infinity.

Use the same deterministic child comparisons as in [the sparse trace](sparse_trace.md#a-single-deterministic-progression-with-a-guaranteed-gap), now through $L_l=16l+512$. For a step fixed modulo $2^l$, and $m\ge16l+496$, the excess cost beyond $M_n/D_m$ is bounded exactly as there by summing $2^{l-(1-H)d}$ over $d>\log_2 D_m$. In this range $\log_2 D_m\ge .90m$ since $\log_2 m/(2m)<.01$ and $H>.918$. Hence the excess summed over $m\ge M\ge16l+496$ is below $200\cdot 2^{l-.072M}$. The total charged at the newly added horizons is at most
$$
 200\sum_{l\ge2}2^{l-.072(16(l-1)+512)}<10^{-6}.
$$
The seed term in each child comparison is constant, so the same conditional averaging argument produces one compatible step $u^\dagger$ satisfying
$$
 0\le \sum_n B_n(D_m,u^\dagger)-\mathbf1_{\tau(7)<\infty}<.012 .
$$
The constants prioritize an explicit gap. This does not assert that the new progression is shorter at small horizons or that the cost of evaluating each character correlation is small.

There is also a direct limitation on lowering the conductor. If only even frequencies in the index are retained, their phases at $x=0$ and $x=Q/2$ agree exactly. The latter represents $7+2^{n-1}$ modulo $2^n$. When seven reaches height one at $n-1$ without having stopped, precisely one of these two lifts first fails at $n$. Their point masses have identical lower-conductor data, so separating these lifts requires higher-conductor information or additional arithmetic input.
