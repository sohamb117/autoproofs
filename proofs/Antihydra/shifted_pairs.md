# A fixed gap of seven and products of small primes

Research draft. This gives an exact amplification for one fixed starting difference. The conditional prime version assumes [Dirichlet GRH as reported by OpenAI](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). I have not independently audited that claim. The missing inequality is at the rightmost value of a distribution. Bounds for almost all starting values do not establish it.

## Two conditional tests

Write $T(x)=\lceil 3x/2\rceil$, $E_N(x)=\sum_{i<N}(T^i(x)\bmod2)$. The original input is 8 and the shifted input is 7. Let $N=3k+1\ge10^6$, $X=N^{24}$. Draw odd primes independently with probability proportional to
$$
 \frac{\ln p}{\sqrt p}\max(0,\min(\ln(X/p),\ln(64p/X))).
$$
Thus $X/64<p<X$. Take $U$ to be their product. Use $r=\lceil N/(15\log_2 N)\rceil$ draws in both tests.

1. Tabulate only the endpoint differences
$$
 G_N(U)=T^N(U)-T^N(U-7).
$$
Let $P_N$ be the probability of the **largest value in the support** of this statistic. Under GRH,
$$
 E_N(7)\le k\quad\Longleftrightarrow\quad P_N>\tfrac32\,2^{-k}. \tag{1}
$$
2. Let $P'_N$ be the probability that
$$
 T^i(U)\bmod2\ \ge\ T^i(U-7)\bmod2 \qquad(0\le i<N).
$$
The equivalence (1) holds with $P'_N$ too. Here one need not identify the largest value in a sampled support.

All probabilities are over the whole finite product space, not empirical frequencies. Either upper bound for all these horizons would suffice for survival, using [the direct check](check.py) for the first million steps. The tests never require evaluating the trajectory of 7 in their definitions. They are much more expensive than direct iteration. They also encode the same hard information via a pair of trajectories.

## 1. Amplification and the edge of the support

First work with $U$ uniform on odd residues modulo $2^N$, using positive representatives above 7. For any integer $x$,
$$
 T^i(x+2^N)=T^i(x)+2^{N-i}3^i\qquad(0\le i\le N),
$$
so the choice of representative has no effect. Every possible word of the first $N$ parities occurs exactly once as $x$ varies over the residues, by solving the recurrence successively modulo descending powers of two. In particular for odd $U$ the initial bit is 1 and the later bits are independent fair bits.

Write $D_i=T^i(U)-T^i(U-7)$, so $D_0=7$. If $D_i$ is even then $D_{i+1}=3D_i/2$. Otherwise $2D_{i+1}=3D_i\pm1$, with plus precisely when the upper input is odd. This first sign is plus and all subsequent branch choices are fair conditional on the past. The sets of children of different integers are strictly ordered and disjoint: the possible children of $2j$ are $\{3j\}$ and those of $2j+1$ are $\{3j+1,3j+2\}$. Thus every endpoint has a unique branch history. The maximal endpoint is $T^N(7)$, attained exactly when every branch uses plus. That is exactly the digit inequality of test 2.

The number of such residues is
$$
 2^{N-E_N(7)},\qquad p_N=\Pr(\text{maximal endpoint})=2^{1-E_N(7)}. \tag{2}
$$
Indeed at each of the $E_N(7)$ odd positions of the maximal trajectory the upper bit is forced to 1. The remaining bits may be chosen arbitrarily. At first failure this gives $2^{2k+1}$ pairs, and the safe and failing probabilities lie on opposite sides of a factor-two gap. Conversely if $E_N(7)\ge k+1$ the probability is at most $2^{-k}$. This direction and normalization are specific to the chosen difference. Replacing 7 by 21 gives $E_4(21)=1$ and $p_4=1$.

**What the amplification produces.** Given the maximal endpoint, the lower parity bits on the free positions are the same fair bits as the upper ones and at forced positions are zero. Hence conditional on that endpoint
$$
 E_N(U-7)\sim\mathrm{Bin}(N-E_N(7),1/2),\qquad
 E_N(U)=E_N(U-7)+E_N(7).
$$
At first failure exactly half of these lower seeds have a deficit at $N$ by the symmetry of $\mathrm{Bin}(2k+1,1/2)$. This gives $2^{2k}$ lower seeds. They all fail immediately at length 1, since $U-7$ is even. They are not $2^{2k}$ new first failures at $N$. In particular the small fraction result in [projection.md](projection.md) cannot give a contradiction from these counts.

**A false strengthening.** The mode cannot replace the rightmost endpoint in the residue calculation. If one allows all residues, at $N=16$ endpoint 4374 has five branches including a minus on the first step, whereas the rightmost endpoint 5165 has ten. The odd-residue law excludes that first minus. For the odd law take $N=28$, $k=9$. The path
$$
 7,11,17,25,38,57,85,128,192,288,432,648,972,1458,2187,3280,
$$
$$
 4920,7380,11070,16605,24908,37362,56043,84064,126096,189144,283716,425574,638361
$$
has nine odd inputs, giving mass $2^{-8}$. The rightmost endpoint 670206 has sixteen odd inputs and mass $2^{-15}$. Thus the mode crosses the proposed threshold while the true right edge stays below it. This is a counterexample to the small-length residue variant only.

## 2. A spectral estimate with a finite threshold

Here are details to make the GRH dependence and constants explicit. Use natural logs in this section. Let $g$ be the triangular weight on $[\ln(X/64),\ln X]$ from the test, centered at $c=\ln(X/8)$ with half-width $l=\ln8$. It is the translate of the convolution of two indicators of $[-l/2,l/2]$. Write $W$ for the total weight over primes.

First, $W>\sqrt X/10$. For details, $\vartheta(y)=\sum_{p\le y}\ln p\le3y$ by bounding primes in each dyadic interval via $\binom{2j}{j}\le4^j$ at powers of two and rounding up. Conversely, for $y=X/2$ and $j=\lfloor y/2\rfloor$,
$$
 \vartheta(y)\ge 2j\ln2-\ln(2j+1)-\sqrt y\,\log_2 y\,\ln y>.6y.
$$
Use $\binom{2j}{j}\ge4^j/(2j+1)$ and bound its log by the prime-power sum up to $2j$ via the floor formula for factorial valuations. Prime powers of exponent at least two have base at most $\sqrt y$ and at most $\log_2 y$ exponents. Thus primes in $[X/32,X/2]$ have log sum above $.2X$ and $g$ there is at least $\ln2$. The estimates apply for $X\ge10^{144}$.

Consider any nontrivial character of the group of units modulo $2^N$. Its inducing character $\chi$ is primitive of conductor $f$ a power of 2, so there is no change on odd primes. With
$$
 F(s)=\int g(u)e^{(s-1/2)u}\,du ,
$$
the one-sided explicit formula is
$$
 \sum_n\Lambda(n)\chi(n)n^{-1/2}g(\ln n)
 =-\sum_\rho F(\rho)-\sum_{j\ge0}F(-2j-\epsilon),\qquad
 \chi(-1)=(-1)^\epsilon .
$$
This is the positive-support case of the [Guinand–Weil formula](https://academic.oup.com/qjmath/article/73/2/539/6378791). Equivalently integrate $-F(s)L'/L(s,\chi)$ on $\Re s=2$ and shift left, counting all zeros including the trivial ones. The inverse Mellin integral gives the displayed weights. For the shift, $F$ decays quadratically in imaginary height on fixed strips, and exponentially on the left from positive support. Use the standard horizontal segments away from zero ordinates or first smooth the compactly supported triangle. There is no negative-log prime term.

Under GRH $|F(1/2+i\gamma)|\le\min(l^2,4/\gamma^2)\le16/(9/4+\gamma^2)$. The completed logarithmic derivative at 2 gives
$$
 \sum_\rho \frac{3/2}{9/4+\gamma^2}
 =\tfrac12\ln(f/\pi)+\tfrac12\psi(1+\epsilon/2)+
 \Re\frac{L'}L(2,\chi)\le\tfrac12\ln f+2 .
$$
Here $\psi$ is the digamma function. The identity follows by taking real parts in the Hadamard product and using the functional equation at 2 and $-1$ to cancel the constant. The sum of trivial-zero contributions is at most $l^2(X/64)^{-1/2}/(1-(X/64)^{-2})<1$. Removing prime powers of exponent at least two costs at most $8l\,(\log_2 X)\ln X$ by the same count as before. Since $N\ge10^6$, the entire prime sum is bounded by $100N$ (the ratio $(\ln N)^2/N$ decreases in this range). Consequently the single-draw probability $\mu$ satisfies
$$
 |\mathbb E_\mu\chi|\le 1000N/\sqrt X\le N^{-10.5}.
$$

## 3. Transfer to the fixed difference

Put $Q=2^{N-1}$, the group size. For $r$ independent factors the nonconstant character averages are bounded by $2^{-.70N}$. For any event with uniform probability $p$ its product-law probability $q$ satisfies
$$
 |q-p|\le 2^{-.70N}\sqrt{Qp}
 =\delta\sqrt{p_0p},\qquad p_0=2^{-k},\qquad
 \delta=2^{-.70N}\sqrt{Q/p_0}<2^{-N/30}.
$$
This follows by Parseval and Cauchy–Schwarz applied to its indicator on the unit group. When $p\le p_0$ the absolute error is at most $\delta p_0$. For $p\ge p_0$ the relative error is at most $\delta$. This proves test 2 directly using (2).

**Why the endpoint-only test also works without full support.** Under the uniform odd law, for every endpoint $y$ strictly below the true maximum,
$$
 \Pr(G_N=y)\le\Pr(G_N>y). \tag{3}
$$
At the first minus in its history, the sibling taking plus has exactly the same prefix probability. Every descendant of that sibling is strictly larger than $y$. This proves (3) even if the sibling later splits many times.

If $E_N(7)\le k$, the true maximum has mass at least $2p_0$ and thus remains in the prime support above the threshold. If $E_N(7)\ge k+1$, its prime mass is at most $(1+\delta)p_0$. If it disappears, let $y$ be the largest endpoint still in the prime support. The event $G_N>y$ has zero prime probability, so its uniform probability is at most $\delta^2p_0$ by the displayed error bound. By (3) the same uniform upper bound holds for $G_N=y$, hence its prime mass is at most $2\delta^2p_0$. This proves (1).

One may even replace the largest atom by position with the following statistic, where $q$ denotes the prime law,
$$
 \sup_y\big(q(G_N=y)-2q(G_N>y)\big).
$$
Indeed for nonmaximal $y$ put $t=\Pr(G_N>y)$ under the uniform law. The expression is at most $-t+3\delta\sqrt{p_0t}\le(9/4)\delta^2p_0$. At the true maximum the expression is just its prime mass. Hence the same threshold works. This version only asks for a one-sided inequality between counts, without identifying any edge.

[The verifier](check_shifted_pairs.py) checks 64 complete small histograms, both mode obstructions, the numerical margins and 224 upper-tail comparisons across shifts and lengths.

This sampling result does not bound the population probability itself from above. In particular one cannot use the GRH mixing estimate a second time as if it made the two trajectories independent. They use exactly the same starting product, and the effect of shift seven is the remaining problem.
