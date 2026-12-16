# Dilation of the singular series for differences of prime sums

The following gives a pointwise mapping for Antihydra using Dirichlet GRH. It does not prove that the resulting prime statistic has the necessary lower bound. I use the [reported Dirichlet GRH statement](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean) as an assumption, without an independent audit.

Let $d_0=7$, $w_i=d_i\bmod2$, $2d_{i+1}=3d_i+w_i$ and $E_N=\sum_{i<N}w_i$. Thus $x_i=d_i+1$ is the orbit of 8. Put $X=2^{2N}$, $V=(2X^3+X)/3$. Use the weighted count of ordered **primes**, with repetitions allowed,
$$
 C(t)=V^{-1}\sum_{X<p_1,p_2,p_3,p_4\le2X\atop p_1+p_2-p_3-p_4=t}
 \prod_{j=1}^4\ln p_j .
$$

**Result.** For $N\ge10^6$,
$$
 \left|5\sum_{i=1}^N\left(\frac{C(6d_i)}{C(2d_i)}-1\right)-E_N\right|<.01. \tag{1}
$$
In fact one can use either the above sum or the product
$$
 \left|\sum_{i=1}^N\log_{6/5}\frac{C(6d_i)}{C(2d_i)}-E_N\right|<.01.
$$
At $N=3k+1$ it suffices to show the product exceeds $(6/5)^{k+1/2}$. The product test is also necessary. A first failure would give a value below that threshold. The preliminary [million-step check](check.py) treats earlier times.

## Exact local calculation

For $t$ even set
$$
 S(t)=\prod_p\left(1+\frac{c_p(t)}{(p-1)^4}\right),\qquad
 c_p(t)=\begin{cases}p-1&p\mid t,\\-1&p\nmid t.\end{cases}
$$
This factor is $p$ times the probability of difference $t$ for four independent uniform nonzero residues modulo $p$. Each nontrivial additive character averages to $-1/(p-1)$ on those residues. The product converges absolutely, and $S(t)>1$ since the factor at 2 is 2 and $\sum_{m\ge2}m^{-4}<1/2$. For every $u\ge1$,
$$
 \frac{S(6u)}{S(2u)}
 =\begin{cases}1&3\mid u,\\6/5&3\nmid u.\end{cases}
$$
Only the 3-factor changes, from $15/16$ to $18/16$ in the second case. Now $2d_{i+1}\equiv w_i\pmod3$. Thus the dilation ratio is exactly $(6/5)^{w_i}$. For $x_{i+1}$ instead it is $(6/5)^{1-w_i}$. This is an identity of absolutely convergent products, unconditional and independent of prime distribution.

It is important to distinguish this feature from a new source of cancellation. Computing the ratio of the two Euler products simply reads the bit at 3. The prime-sum representation below supplies another expression, and an estimate that just applies the circle method separately to its entries returns to that same bit.

## Transfer to actual primes with an explicit margin

Here are details to avoid a uniformity assumption about shifts as large as the orbit. For $|t|\le\sqrt X$ I obtain
$$
 |C(t)-S(t)|<N^{-2}. \tag{2}
$$
For odd $t$ take $S(t)=0$. Put $e(u)=\exp(2\pi i u)$, $A(\alpha)=\sum_{X<p\le2X}(\ln p)e(p\alpha)$ and $D(\beta)=\sum_{X<m\le2X}e(m\beta)$. Then $VC(t)$ is the $t$-th Fourier coefficient of $|A|^4$. The corresponding coefficient $V_t$ of $|D|^4$ satisfies $V_0=V$ by the triangular pair count and $|V_t-V|\le X^2|t|$ by its unit Lipschitz bound on the integers.

For $(a,q)=1$, $q\le X^{3/4}$, and $\alpha=a/q+\beta$, one has
$$
 \left| A(\alpha)-\frac{\mu(q)}{\phi(q)}D(\beta)\right|
 \le 10^{10}(\ln X)^3\sqrt q\, X^{.55}(1+X|\beta|). \tag{3}
$$
Here is a direct check of uniformity. For a nonprincipal character $\chi$ modulo $q$ and any $t$, take a logarithm of $L(s,\chi)$ in the disk centered at $2+it$ of radius 1.49. This is possible by GRH, including for imprimitive characters since the removed Euler factors vanish only on the imaginary axis. By partial summation and bounded character sums over a period, $|L(s,\chi)|\le q|s|/\Re s\le10q(2+|t|)$ there. At the center $|\log L|\le\log\zeta(2)<1$ by the Euler series. Hence
$$
 |L'/L(\sigma+it,\chi)|\le10^4\log(20q(2+|t|))\quad(.55\le\sigma\le2).
$$
Indeed each Taylor coefficient of positive index $k$ of the logarithm has absolute value at most $2\log(20q(2+|t|))/1.49^k$, by integrating the nonnegative upper bound minus the real part on the circle against a Fourier mode. Sum the differentiated series at radius 1.45.

For a half-integer $y\in[X-1,2X+1]$ truncate Perron's integral for $-L'/L$ at height $T=X^3$ and real part 2. The error is below $100X^2\log^2(2X)/T$. Indeed for $u=y/m\ne1$ the tail of the kernel $u^s/s$ after the factor $1/(2\pi i)$ costs at most $2u^2/(T|\ln u|)$ by integration by parts. Outside $[y/2,2y]$ sum with $\Lambda(m)\le\ln m$ and $\sum_{m\ge2}(\ln m)/m^2<2$. Inside, use $|\ln u|\ge|m-y|/(2y)$ and sum reciprocal half-integers. Shift to $.55$. The two horizontal integrals cost at most $10^6 X^2\ln X/T$ in total. The new vertical integral costs at most $10^7 X^{.55}\ln^2 X$ by the log derivative estimate and integrating $1/|s|$. Thus all needed nonprincipal partial sums have this bound with $10^8$ in place of $10^7$.

The principal term follows from [Grenié–Molteni, Corollary 1.2 over the rationals](https://sites.unimi.it/molteni/research/papers-pdf/33-molteni-Explicit_versions_of_the_prime_ideal_theorem_for_Dedekind_zeta_functions_under_GRH.pdf#page=2). Higher powers cost at most $\sqrt{2X}\ln(2X)$ by summing over their prime bases. There are no primes dividing $q$ in the summation interval. Expanding $e(am/q)$ in multiplicative characters on the units gives principal coefficient $\mu(q)/\phi(q)$ and coefficient one-norm at most $\sqrt{\phi(q)}$ by Parseval. Partial summation now yields (3).

Let $Y=X^{1/32}$. Take disjoint arcs of radius $Y/X$ around the reduced fractions with $q\le Y$, on the circle. On these arcs (3) costs at most $X^{.61}$ since $\ln X\ge10^6$. The total arc length is at most $2Y^3/X$. Since the model has modulus at most $X$, replacing fourth powers on the arcs costs at most $64 X^{3+.61}Y^3/X$ before division by $V$.

Off these arcs use a Dirichlet approximant $q\le\lfloor X^{3/4}\rfloor$, $|\beta|\le 2X^{-3/4}/q$. The error in (3) is at most $X^{.94}$. If $q>Y$, the main term is bounded by $X\sqrt{2/Y}$ using $\phi(q)\ge\sqrt{q/2}$, immediate on prime powers. Otherwise $|\beta|>Y/X$, so the geometric sum is at most $X/(2Y)$. Thus $|A|\le X^{.987}$ there. Parseval gives $\int|A|^2\le X\ln^2(2X)$, hence this part costs at most $X^{2.974}\ln^2(2X)$.

Extend each model integral in $\beta$ to the whole circle. The omitted fourth-power tail per arc before the coefficient weight is at most $X^3/Y^3$ by the geometric sum bound. The sum of absolute coefficient weights over all arcs is at most $\sum_{q\ge1}\phi(q)^{-3}\le 9$. The complete model is
$$
 V_t\sum_{q\le Y}\frac{\mu(q)^4 c_q(t)}{\phi(q)^4},\qquad
 c_q(t)=\sum_{a\bmod q,\ (a,q)=1}e(-at/q).
$$
The full series is $S(t)$ by the Chinese remainder theorem. Its omitted absolute tail is at most $9/\sqrt Y$ by the same totient bound and an integral comparison. Combining the four errors after dividing by $V$, including $9X^2|t|/V$, gives less than $1000 X^{-.01}<N^{-2}$. This proves (2).

All required shifts are below $\sqrt X$ since $d_i\le8(3/2)^N$. The singular ratios are at most $6/5$, with denominators above 1. Hence replacing each ratio by the prime ratio costs at most $3/N^2$, or at most $20/N^2$ in its base-$6/5$ logarithm. This gives (1) and the product test.

[Small tests](check_prime_gaps.py) enumerate all local quadruples through 13, check both dilations over 10,000 inputs, and compare direct four-prime enumeration to Fourier convolution on small ranges. At $X=524288$ the Fourier calculation gives 7.998026 for the first twelve inputs, whose exact count is 8. These floating-point examples do not test the large-$X$ error bound.
