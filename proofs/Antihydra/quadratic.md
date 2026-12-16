# The distinguished prime is 3

A research draft for the exact seed 8. The first part gives a finite test with two quadratic Dirichlet characters per step, assuming [Dirichlet GRH as reported by OpenAI](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). The second combines GRH and the [reported moving binary forms theorem](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex). Neither manuscript is independently verified here. I have not checked priority.

## The sign occurs at a single prime

Let $d_0=7$, $2d_{i+1}=3d_i+w_i$, $w_i=d_i\bmod2$ and $E_N=\sum_{i<N}w_i$. The [prime discovery analysis](discoveries.md) identified the integer
$$
 M_i=\lfloor 3d_i/2\rfloor+1.
$$
For even $d_i$ this is 1 modulo 3, and for odd $d_i$ it is 2 modulo 3. Thus with the Legendre symbol
$$
 S_N(3):=\sum_{i<N}\left(\frac{M_i}{3}\right)=N-2E_N,\qquad
 B_N=3E_N-N=\frac{N-3S_N(3)}2.
$$
In particular at first failure $S_N(3)=(N+2)/3$. The relation is elementary. It gives a different analytic problem from the [first-hit forest transform](primitive_trace.md), whose indexing family grew exponentially with $N$.

## A finite zero statistic

Write $\operatorname{sf}(v)$ for the product of primes with odd exponent in $v$. If $\operatorname{sf}(M_i)\in\{1,2\}$ set $v_i=7M_i$, otherwise $v_i=M_i$. The factor 7 has symbol 1 at 3. For $u=v_i,2v_i$ put $r=\operatorname{sf}(u)$ and take $D(u)=r$ for $r\equiv1\pmod4$, $4r$ otherwise. These are positive fundamental discriminants greater than 1. The associated even primitive characters $\chi_D=(D/\cdot)$ have
$$
 \chi_{D(v_i)}(3)=(M_i/3),\qquad
 \chi_{D(2v_i)}(3)=-(M_i/3)
$$
where the parentheses on the right denote Legendre symbols.

Use natural logarithms except for $\log_2$. Set $m=4\lceil\log_2(64N)\rceil$, $T=8m$. Let $b$ be the probability density of a sum of $m$ independent uniforms on $[-1/(4m),1/(4m)]$. It is supported in $[-1/4,1/4]$, symmetric and maximized at zero, so $b(0)\ge2$. Unimodality follows inductively by integrating over centered translates of an interval. Put
$$
 H(t)=\frac{2\cos(t\ln3)}{b(0)}
 \left(\frac{\sin(t/(4m))}{t/(4m)}\right)^m,\qquad
 Z_D=\sum_{|\gamma|\le T} H(\gamma),
$$
with the continuous value at zero. Count both signs and multiplicity of nontrivial zeros $1/2+i\gamma$ of $L(s,\chi_D)$. Define
$$
 A_N=\frac{\sqrt3}{4\ln3}\sum_{i<N}(Z_{D(2v_i)}-Z_{D(v_i)}).
$$
**Claim under GRH.** $|A_N-S_N(3)|<0.1$ for all $N\ge1$. Consequently
$$
 \boxed{\text{Antihydra survives forever}\iff A_N<(N+1)/3
 \quad\text{for all }N\equiv1\pmod3.}
$$
At any failing candidate length the signed sum is at least $(N+2)/3$, whereas at any surviving length it is at most $N/3$. Test only candidate lengths since the first downcrossing has score $-1$.

### Proof

Take the transform convention $H(t)=\int g(u)e^{itu}\,du$, so
$$
 g(u)=\frac{b(u-\ln3)+b(u+\ln3)}{b(0)}.
$$
We have $g(0)=0$, $g(\ln3)=1$ and $g(\ln n)=0$ at all other positive integers, since $1/4<\ln(4/3)$. The [explicit formula for primitive characters, Gao and Zhao §2.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/E2797AB87821D34E487978622A264AEE/S0010437X10004914a.pdf#page=7) in this normalization gives the full zero sum as
$$
 g(0)\ln(D/\pi)+G(H)-2\sum_{n\ge2}\frac{\Lambda(n)\chi_D(n)}{\sqrt n}g(\ln n),
$$
where the gamma term $G(H)$ is common to the even characters. One may convolve $g$ with arbitrarily narrow smooth even approximate identities first. Dominated convergence applies because $H(t)=O_m((1+|t|)^{-m})$ and the smoothing multipliers have modulus at most 1. Subtracting the two sums cancels the gamma term and doubles the prime contribution with the indicated sign. The full statistic is exactly $S_N(3)$.

For clarity, use the completed function $\Lambda_D(s)=(D/\pi)^{s/2}\Gamma(s/2)L(s,\chi_D)$. By the functional equation and the Hadamard product paired about $1/2$, under GRH
$$
 \sum_\gamma\frac{3/2}{9/4+\gamma^2}
 =\frac{\Lambda_D'}{\Lambda_D}(2)
 \le\tfrac12\ln D+1.
$$
Indeed the gamma logarithmic derivative at 1 is negative and $|L'/L(2)|\le\sum_{n\ge2}(\ln n)/n^2<1$ by separating 2 and 3 then using the integral from 3. For $|\gamma|>T\ge192$ the summand exceeds $1/\gamma^2$. Since $D\le56 M_i\le448(3/2)^N$, the sum of $1/\gamma^2$ over the tail is at most $N+10$. Also $|H(t)|\le 2^{-m}T^2/t^2$ for $|t|>T$. Even omitting the prefactor $\sqrt3/(4\ln3)<1$, the total discarded contribution is bounded by
$$
 128m^2 N(N+10)2^{-m}<0.1,
$$
using $m\le28\sqrt N$ and $2^m\ge(64N)^4$. This proves the claim. GRH permits use of real ordinates and the positive comparison above. The full explicit-formula identity also holds with complex spectral parameters.

## What the moving-form theorem adds

Here is an independence statement about this particular family. For any fixed $c<\sqrt{2\ln(3/2)/\ln3}$ with $c>0$, remove a set of $O_c(\ln(2N))$ indices from $[0,N)$. On **every** remaining subset in a window $[t,t+c\sqrt t]$, the $M_i$ are independent modulo rational squares, even after adjoining 2 and 7. More precisely, no nonempty product of distinct retained $M_i$ is a square times $2^e7^f$ for integers $e,f$.

To prove it, put $a=\ln(3/2)$, $b_*=(c^2/2)\ln3$ and choose $0<\epsilon<(a-b_*)/2$. Let $R_i$ be the product of primes above 3 dividing $M_i$. All but $O_\epsilon(1)$ indices per dyadic interval satisfy $\ln R_i\ge (a-\epsilon)i$. Otherwise in a short interval $[t,t+u]$ containing $k$ exceptions, the moving-form bound (3) in [the preceding proof](discoveries.md) gives
$$
 (k-3/2)at\le k(a-\epsilon)(t+u)+A_k(1+u).
$$
First choose $k\epsilon>3a/2$ and then $u/t$ sufficiently small. Cover each dyadic interval by a fixed number of such pieces. As $\operatorname{sf}(M_i)\ge R_i^2/M_i$, its logarithm on retained indices is at least $(a-2\epsilon)i-O(1)$.

For $j<i$ and $h=i-j$, view the two endpoints at time $j+1$ as $d_{j+1},d_{j+1}+1$, one equal to $M_j$. The later new endpoint is strictly inside this original interval after backward rescaling, by nestedness. Thus $2^hM_i=3^h d_{j+1}+v$ with $0<v<3^h$. It follows that $\gcd(M_i,M_j)<3^h$. For the largest index $i$ of a proposed relation, all primes in its squarefree part other than 2 and 7 must divide earlier terms. Their product is bounded by $\prod_{1\le h\le c\sqrt i}3^h\le\exp(b_*i+O_c(\sqrt i))$. This contradicts the lower bound once $i$ is large. Remove the finitely many early indices too. Each retained $M_i$ has in fact a prime of odd multiplicity absent from **all** its predecessors within this window.

For comparison, the same proof and $\operatorname{sf}(M_i)\le M_i$ give
$$
 \sum_{i<N}\ln D(v_i)\sim\sum_{i<N}\ln D(2v_i)\sim\tfrac12 a N^2.
$$
This explains the precision needed. A crude estimate by total log conductor costs a quadratic amount, whereas survival requires a linear one-sided estimate.

## The missing direction

GRH and the moving forms have distinct roles here. Independence makes a fixed short list of signs unbiased when the testing prime varies. It does not make them unbiased at 3. In fact exchanging any selection of the two twists changes the corresponding exact signs while preserving the entire unordered list of zero sets, the conductor asymptotic, and independence modulo the span of 2 and 7. Any estimate invariant under those exchanges cannot give the required upper bound. The arithmetic orientation of each pair remains essential. Generating the family also uses the integer orbit, so this is not a computational shortcut.

## Checks and a combined consequence

[The varying-prime argument](varying_prime.md) uses both reported results to bound the proportion of testing primes displaying a bias of at least one third anywhere in a dyadic interval of prefix lengths. It does not give the missing estimate at 3.

[The numerical diagnostic](zeros_three.py) uses python-flint and a sign scan of Hardy Z with spacing $1/16$ and 23 bisections per change. For $N=4$, $m=32$ and $T=256$ it gave the following values. This scan can miss zeros of even multiplicity or clusters. It is not a certified zero count.

| $M_i$ | $D(v_i),D(2v_i)$ | Positive sign-change counts | Normalized contribution | Exact target |
|---:|---:|---:|---:|---:|
|11|44, 88|264, 292|−0.9999999989014983|−1|
|17|17, 136|225, 311|−0.999999999268374|−1|
|26|104, 13|300, 215|−1.0000000007849252|−1|
|40|40, 5|261, 176|0.9999999998037008|1|

[The independent integer tests](check_quadratic.py) check the Legendre identity and numerical tail inequality through 1,000, 39,180 pairwise gcd inequalities, and 643,188 square tests including multipliers 1, 2, 7, 14 and subsets up to triples looking back $\lfloor0.8\sqrt i\rfloor$ indices. None of the tested products was a square. This checks finite examples only.
