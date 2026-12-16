# A conditional bound for the quadratic sign sum as the prime varies

This combines the two reported results used in [the quadratic test](quadratic.md). Throughout, the integer orbit is the one from **seed 8**. Only the prime used to read the signs varies. The target is at the single prime 3, outside the asymptotic averaging regime.

For each odd prime $p$ put $S_n(p)=\sum_{i<n}(M_i/p)$ with the Legendre symbol, including zero for divisibility. Assume the [moving binary forms theorem](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex) and [Dirichlet GRH](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). For every fixed positive integer $r$ I obtain, for $X\ge 3$,
$$
 \frac{\#\{X<p\le2X:\exists n\in[N,2N],\ |S_n(p)|\ge n/3\}}
 {\pi(2X)-\pi(X)}
 \ll_r N^{-r}+N/\sqrt X. \tag{1}
$$
In particular one may take $X=N^{2+\epsilon}$ for any fixed $\epsilon>0$. The absolute values cover bias in both directions. No statistical independence between primes or orbit steps is assumed.

## 1. Bounded-order independence on long blocks

Use the exceptional-index estimate in [the quadratic test](quadratic.md) with $\epsilon_0=a/8$, $a=\ln(3/2)$. Outside $O(1)$ indices per dyadic interval $[t,2t)$, the squarefree part of $M_i$ has log at least $(3a/4)i-O(1)$. In addition $\gcd(M_i,M_j)<3^{i-j}$ for $i>j$ by the nested endpoint identity there.

Split each dyadic interval into $O_r(1)$ pieces of length at most $\delta t$ (use singletons at the initial bounded scales), with $2r\delta\ln3<a/2$. In one such piece every nonempty subset of at most $2r$ retained terms has nonsquare product. Otherwise all primes of odd multiplicity in the largest-index term must divide the other terms, contradicting the gcd bound. Discard bounded early indices as well. The point is that the piece has length proportional to $t$ because the independence order is now fixed.

## 2. The prime average

Fix a nonnegative smooth function $W$ supported in $(1/2,3)$ with $W\ge1$ on $[1,2]$. Use weights $(\ln p) W(p/X)/X$ on odd primes. These have bounded total mass. If $m$ is a positive nonsquare then
$$
 \left|\sum_{p>2}\frac{\ln p}X W(p/X)(m/p)\right|\ll_W\frac{\ln(2m)}{\sqrt X}. \tag{2}
$$
For completeness, take the fundamental discriminant $D$ of the squarefree part of $m$. Apply the [same explicit formula, §2.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/E2797AB87821D34E487978622A264AEE/S0010437X10004914a.pdf#page=7) to the primitive even quadratic character, with $g(u)=e^{u/2} W(e^u/X)$ for positive $u$, extended evenly. It vanishes near zero. Its transform is $O_W(\sqrt X/(1+\gamma^2))$ by integration by parts twice. Under GRH the log derivative bound at 2 in the preceding note bounds the total zero term by $O_W(\sqrt X\ln(2D))$. The gamma integral costs $O_W(\sqrt X)$ by logarithmic growth of the digamma function. The prime side is twice the smoothed character sum over prime powers with von Mangoldt weights. Higher powers contribute $O_W(\sqrt X)$ using $\vartheta(y)\ll y$ and summing over exponents up to $\log_2(3X)$. The difference on primes dividing $2m$ costs $O_W(\ln(2m))$ before division by $X$. This proves (2).

## 3. Moments and the prefix maximum

On any subset of a single retained piece of size $l$ in $[t,2t)$, expand the weighted $2r$-th moment of the sign sum. Only tuples with every index occurring evenly can have square product, by step 1. There are $O_r(l^r)$ such tuples and their contribution per tuple is bounded. For every other tuple the logarithm of the product is $O_r(t)$, so (2) bounds the absolute moment by
$$
 O_r(l^r+l^{2r}t/\sqrt X).
$$
The weighted $L^{2r}$ norm is therefore $O_r(\sqrt t+t(t/\sqrt X)^{1/(2r)})$. Apply the triangle inequality over the bounded number of pieces per scale and then sum geometrically. The $O(\ln(2n))$ discarded terms fit in $O(\sqrt n)$. The result for each fixed prefix is
$$
 \sum_{p>2}\frac{\ln p}{X}W(p/X)|S_n(p)|^{2r}
 \ll_r n^r+n^{2r+1}/\sqrt X.
$$
Take a grid in $[N,2N]$ with spacing at most $N/12$, including the endpoints, using a bounded number of integers for $N\ge24$. If the event in (1) occurs, some grid point has absolute sum at least $N/4$ since a step changes the sum by at most one. Use Markov's inequality, sum over the grid and use $\pi(2X)-\pi(X)\asymp X/\ln X$ by the prime number theorem. Bounded small $N$ are harmless. This proves (1).

**Limitation.** Even if the prime interval included 3, an exceptional fraction tending to zero would not by itself exclude an individual exception. In (1) the term $N/\sqrt X$ is already vacuous for small $X$. The proof gives no upper bound below $n/3$ at 3.
