# Signed character correlations at a candidate failure

This extends the [affinity estimate](affinity.md) to a common arbitrary digit phase and to actual first hits. The bounds below control individual signed correlations. Their sum at seven remains open.

## Result

Let $n\equiv1\bmod3$, $n\ge13$, and $T(d)=\lceil3d/2\rceil$. Write $w_i=T^i(d)\bmod2$, $E_i=\sum_{l<i}w_l$, $h_i=1+3E_i-i$ and $\tau$ for the first zero of $h$. On odd residues modulo $2^n$ set
$$
 F(d)=\mathbf1_{d\equiv7\bmod32,\ h_n\le0},\qquad
 J(d)=\mathbf1_{d\equiv7\bmod32,\ \tau=n}.
$$
For **every primitive** $\eta\bmod 2^n$, with normalized Fourier coefficients and $H=\log_2 3-2/3$, we obtain
$$
 |\widehat F(\eta)|\ll 2^{-(3/4-H/2+.02)n}\ll 2^{-.3108 n},
 \qquad
 |\widehat J(\eta)|\ll n^2\,2^{-(3/4-H/2+3\cdot10^{-9})n}. \tag{1}
$$
The second saving over the two-piece Cauchy bound is small. For the first estimate the explicit bound $1024\cdot2^{-.3108n}$ works. It applies unchanged if each deficient count $E_n=e$ is multiplied by any complex scalar of modulus at most one.

## The signed pairs that matter

Let $j=n+1$, $f(d)=(-1)^{w_n}F(d)$ on odd residues modulo $2^j$. Use the full zero weights $Z_\chi$ from [the ratio formula](ratio_shell.md). For primitive $\chi\bmod 2^j$ form the average
$$
 a_\chi=\frac1{16}\sum_{\xi\bmod32}\widehat f(\chi\xi)Z_{\chi\xi}
       =\widehat f(\chi)\chi(7).
$$
The equality is exact by the selection of seven in the explicit formula. The last bit sign makes the imprimitive coefficients zero. For each $\eta$ of conductor $2^n$ lift it to level $j$ and sum
$$
 C_\eta=\sum_{\chi\ {\rm primitive}\bmod 2^j} a_{\chi\eta}\overline{a_\chi}
 =\eta(7)\widehat F(\eta).
$$
This is Fourier inversion of $|f|^2=F$. Thus the first bound of (1) holds after retaining **all** signs and summing the character pairs with that particular ratio. Moreover
$$
 \sum_{\operatorname{cond}(\eta)=2^n} C_\eta
 =\tfrac12[F(7)-F(7+2^{n-1})].
$$
At a first hit at $n$ the parent has height one and the last bit is zero. The sibling has final height three. The sum must then be $1/2$. All formulas work with $J$ in place of $F$ too. In particular to exclude a first failure it is enough to bound the real part of the sum using $F$ strictly below $1/2$ at each candidate. No avoidance of earlier failures is required in constructing these coefficients.

As a consequence even removing any $2^{.31n}$ ratios costs at most $1024\cdot2^{-.0008n}$. At $n\ge30000$ this is below $10^{-4}$. A failure would require a coherent sum on the remaining ratios. The bound is uniform in the phase of each ratio, and cannot by itself yield the needed cancellation over the remaining family of size about $2^n$.

## Uniform phase estimate

Write $L=\lceil n/2\rceil$, $R=\lfloor n/2\rfloor$. Give words probability $P(w)=(2/3)^n2^{-E_n}$. Define
$$
 S(\theta)=\sum_{w:\, w_0\ldots w_4=11101}
 \sqrt{P(w)}\,e(\theta E_n)\overline{\eta(d(w))},\qquad e(x)=\exp(2\pi ix),
$$
where $d(w)=-\sum_{i<n}2^i3^{-i-1}w_i\bmod2^n$ is the inverse parity map. The first differing bit fixes the valuation of a difference, so the map is bijective.

Split after $L$ bits. The two pieces give $d=u+2^L3^{-L}v$ with $u$ the inverse prefix sum taken modulo $2^n$, $v$ the inverse suffix sum modulo $2^R$. On $1+2^L z$ the character is $e(bz/2^R)$ with $b$ odd. The inner sum is $2^{R/2}$ times a unitary Fourier transform of the suffix at $r=b3^{-L}u^{-1}\bmod2^R$. Group the prefixes by their first $R$ bits. At most one extra prefix bit is summed, costing at most $\sqrt2$ by Cauchy. Thus
$$
 |S(\theta)|\le\sqrt2\,2^{R/2}\sum_{u\bmod2^R,\ u\ {\rm odd}}
 \sqrt{P_R(u)\rho_\theta(b3^{-L}u^{-1})},
$$
where $P_R$ is the prefix probability restricted to 11101 and $\rho_\theta$ is the squared modulus of the unitary Fourier transform. The change from $u$ to $r$ respects every nested split modulo powers of two. Past the first five bits, the prefix probabilities split as $1/3,2/3$ in some order.

For the suffix, expanding the independent digits gives
$$
 \rho_\theta(r)=\prod_{i=1}^R p(\theta+y_i),
 \quad y_i=\frac{r3^{i-R-1}\bmod2^i}{2^i},
 \qquad p(x)=\frac12+\frac{\sqrt2}{3}\cos(2\pi x).
$$
At each refinement the two phases differ by $1/2$, so these factors are conditional probabilities. If $x=\theta+y$ is a candidate phase, its next candidate is $(3x-\theta)/2$ up to a half turn. Thus the maximum possible affinity over $m$ further splits is bounded by $V_m(x,\theta)$ with $V_0=1$ and
$$
 a=\sqrt{p(x)/3}\ V_m((3x-\theta)/2,\theta),\qquad
 b=\sqrt{p(x+1/2)/3}\ V_m((3(x+1/2)-\theta)/2,\theta),
 \qquad V_{m+1}=\max(a+\sqrt2 b,\sqrt2 a+b).
$$
Both child assignments of prefix mass are allowed. Half turns merely exchange them.

[The integer certificate](check_phase_affinity.py) proves uniformly in $x,\theta$
$$
 V_{64}\le .1653278 < 1/6.
$$
It uses 2048 closed cells in each variable, keeping the same phase cell throughout. For indices $i,t$ the first child image is covered by three consecutive cells from $\lfloor(3i-t-1)/2\rfloor$, the second shifted by half the grid. The cell probabilities are bounded as in [the previous certificate](affinity.md), using a degree-20 cosine expansion and adding $10^{-6}+1.6/2048$. All roots and updates round up at scale $10^7$ using integers, with overflow checks.

Conditioning successively on blocks of 64, the affinity is at most $6^{-\lfloor(R-5)/64\rfloor}$ for $R\ge5$. Incomplete or forced levels cost at most one. Since $6^{25}>2^{64}$ this is at most $8\cdot2^{-.02n}$. Extract each exact count $e\le (n-1)/3$ by integrating in $\theta$. Removing the digit weight and normalizing costs in total at most
$$
 2^{1-n}(3/2)^{n/2}\sum_{e\le(n-1)/3}2^{e/2}
 \le 8\cdot2^{(-1+H/2)n}.
$$
This proves the first assertion of (1).

## Keeping the first-hit condition

Here the count is fixed. We bound the weighted word sum with $\sqrt P$ and the first-hit restriction before removing the weight. Group prefixes by height at $L$, retaining only live prefixes. This costs $O(n)$ groups. For a fixed height the suffix feasibility depends on the suffix alone. Divide the suffix chronologically into $m=\lfloor R/B\rfloor$ complete blocks of length $B=512$ and one possible remainder. Call a block high if its starting height exceeds $B$.

**At least half high.** Group by the counts in the complete blocks, at most $513^m$ choices. Each starting height is now fixed. In each high block positivity is automatic, and the count restriction can be imposed by integrating one common phase per block. In all other blocks leave the actual word masks, including the count, in place. For a final high block ending at the requested zero height the count is infeasible, so discard it.

The squared transform of this product can be analyzed one block at a time in reverse order. In detail, for a block of length $s$ with $l$ later bits its factor is the squared modulus of a normalized transform
$$
 2^{-s/2}\sum_v g(v)e(-r c v/2^{s+l})
$$
where $c$ is odd and $v$ is the inverse block sum taken at the displayed precision. Given $r\bmod2^l$, summing this square over the $2^s$ refinements gives $\sum_v|g(v)|^2\le1$ by orthogonality, since $v$ is bijective modulo $2^s$. Thus masked blocks cost at most one by Cauchy. High blocks give eight factors of $1/6$ by the uniform phase calculation, except we can discard one complete block touching the first five forced prefix bits in reverse pairing. Prefix restrictions may be dropped when bounding the sum of absolute values after transforming the suffix. The total bound per starting height is
$$
 \sqrt2\,2^{R/2}\,6^8(513/6^4)^m.
$$

**More than half low.** Keep all these suffixes in a single mask per starting height. Their squared norm is at most the probability of this event for unrestricted tilted digits. To bound it, group the $m$ sampled starting heights in chunks of $D=64B$ samples. From any height, after $sB$ steps the height equals a translate of three times a binomial variable of parameters $(sB,1/3)$. Each atom is at most $2/\sqrt{sB}$. Indeed on $|x|\le1/2$ the binomial characteristic function has modulus at most $\exp(-16sB x^2/9)$ by $\sin(\pi |x|)\ge2|x|$, and Fourier inversion suffices. In any full chunk the expected fraction $U$ of samples in $[1,B]$, conditionally on the starting height, is at most
$$
 D^{-1}+4(B/3+1)/\sqrt{BD}<1/5.
$$
Hence $\mathbb E(2^U\mid\text{start})\le6/5$. With $q=\lfloor m/D\rfloor$ full chunks the desired event requires $\sum U\ge q/2-1$. Its probability is at most $2(6/(5\sqrt2))^q$. By Cauchy on the prefix and suffix transforms this costs the square root of that probability times $\sqrt2\,2^{R/2}$. Since $\log_2(5\sqrt2/6)>.23$ and $.23/(4BD)>3\cdot10^{-9}$, this gives the stated saving after removing the fixed count weight. It also absorbs the faster exponential from the high case.

[Signed Fourier checks](test_signed_ratio.py) compare the complete ratio correlations against direct enumeration at $n=13,16,19$ for both masks with arbitrary nuisance prime weights. The interval certificate is independent of these numerical checks.
