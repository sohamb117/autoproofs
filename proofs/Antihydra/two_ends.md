# Using both ends of a first-failure word

Research proof for independent review. This strengthens the interval estimate for most horizons in [reverse_gaps.md](reverse_gaps.md). The new step is chaining rational equalities across *many* nearby horizons. This permits short blocks relative to their position. No conjectural input is needed.

## Claim

Use $d=7a$, $T(d)=\lceil3d/2\rceil$, and start at height one, adding $3(d\bmod2)-1$ before each iteration. Write $X=2^D$, $K=\lfloor(2X)^{.45}\rfloor$. Except for $O(X^{1-\eta})$ integers $N\in[X,2X)$ for some absolute $\eta>0$, the following holds for $N\equiv1\bmod3$.

Fix any surviving odd multiplier prefix $a\equiv a_0\bmod 2^L$, $1\le L\le K$, of final height $h$. Put $m=N-L$, $Q=2^m$, $k=(m-h)/3$. Let $A$ be the residues $z\bmod Q$ such that $a=a_0+2^Lz$ first reaches height zero at $N$. For every circular interval of length $R\ge Q2^{-K}$,
$$
 |A\cap I|=\frac h m\binom mk\frac RQ(1+O(X^{-.001})).
$$
In particular one may take $a_0=1$, if the prescribed prefix survives, and $1\le z\le 2^{m-K}$. This gives many actual first failures with $a\equiv1\bmod 2^L$ and $1<a\le 1+2^{N-K}$. The result is asymptotic. Even the exceptional set of horizons is far too large to exclude a single first failure of seven.

## Short forward blocks

Index positions from zero in the full word. Write
$$
 t_i=[-u/(7\cdot3^{i+1})]_{2^{N-i}},\quad x_i=t_i/2^{N-i},\quad
 e_i=2x_i-3x_{i+1}.
$$
Brackets are centered residues using modular inversion. These are the phases and integer errors for the normalized Fourier coefficient on $A$ as in [the inversion formula](reverse_gaps.md). Use all integer frequencies $|u|\le 2^{3K}$, including zero for injectivity tests.

Take $i_0=\lceil10^8K\rceil$, $i_{j+1}=\lceil1.01i_j\rceil$, and blocks $[i_j,i_{j+1})$ ending by $X/8$. Write $i=i_j$, trim $\lceil10^{-6}i\rceil$ indices from each end to obtain $[r,t)$. Call a horizon bad for this block if the trimmed error word fails to distinguish frequencies. Subtracting two recurrences gives $\Delta t_r=3^{t-r}\Delta t_t$, hence
$$
 7\cdot3^{t+1}\Delta t_t=b+2^{N-r}A_N,\quad
 0<|b|\le2^{3K+1},\quad 0<|A_N|\le8\cdot3^{r+1}.
$$
Here $b$ is a signed frequency difference. The last inequalities follow from $|\Delta t_r|<2^{N-r}$ and $3^{t+1}>|b|$.

If $N,N+s$ are bad with $0<s\le .01584i$, choose one witness per bad horizon, denoting the second by primes. Then
$$
 3^{t+1}\mid 2^s A' b-A_N b'.
$$
The absolute value is smaller than the modulus since $.01584i+3K+6<(t-r)\log_2 3$ for large $X$. Thus $2^N A_N/b$ is identical at the two horizons. This equality persists along a chain of arbitrarily many consecutive gaps at most $.01584i$. Comparing the two extremes by 2-adic valuations shows that the whole chain has span at most
$$
 (r+1)\log_2 3+3+3K+1<1.5851i .
$$
Distinct maximal chains are separated by more than $.01584i$. This is stronger than a pairwise exclusion when the allowed gap is much smaller than the span.

## Concentration over the horizon

Let $d=\lfloor\log_2 i\rfloor$. In every aligned parent interval of $2^{d+23}$ horizons inside $[X,2X)$ mark the aligned children of length $2^{d-20}$ meeting the bad set. Use only blocks for which $d+23\le D$, dropping $O(1)$ blocks. Within a parent each chain costs at most $(1.5851+2^{-19})i$ after rounding outwards. Gaps between rounded chains exceed $(.01584-2^{-19})i$. Pair each chain except the last with the following gap. The marked fraction is at most
$$
 \frac{1.5851+2^{-19}}{1.5851+.01584}+\frac{1.586}{2^{22}}<.99012.
$$
For uniform $N$ conditional on the binary digits above the child selection (i.e. fixing the parent), the chance of being unmarked is at least $.00988$.

Split the indices $j$ by residue modulo 3200. In each class the digit ranges are disjoint because $1.01^{3200}>2^{44}$. Reveal them from coarse to fine. The unmarked indicators dominate Bernoulli trials of parameter $.00988$ by sequential coupling. Thus except with probability $O(\exp(-c\ln X))$, the weighted sum of unmarked indicators with weights $1/\ln i_{j+1}$ is at least $.00985$ times the full weight in each class. Indeed each class has $\asymp\ln X$ trials with weights between $1/\ln X$ and $3/\ln X$, so the bounded independent variable Hoeffding inequality gives this estimate. A fixed union bound suffices. Unmarked implies good. The choice of exceptional horizons is independent of $L,a_0$.

## Joining the two estimates

Add the reverse blocks from [sections 1–4 of the earlier proof](reverse_gaps.md) with $s_0=4K+10$, $s_{j+1}=\lceil2.72s_j\rceil$ up to $X/8$, occupying $[N-s_{j+1},N-s_j)$. Their trimmed injectivity is unconditional. For each retained block use size parameter $v=i_{j+1}$ or $s_{j+1}$ respectively. Let $S=\sum 1/\ln v$ and let $B$ count the blocks. Riemann sums in log scale give
$$
 S\ge\ln(1/.45)\left(\frac1{\ln 2.72}+\frac{.00985}{\ln 1.01}\right)-o(1)>1.588,\quad
 B\ge .89\ln X
$$
for sufficiently large $X$. The reverse blocks alone give at least $.54\ln X$ blocks and the forward weight exceeds $.78$, giving at least $.78(.45\ln X)$ additional blocks.

For clarity, use independent bits of exact parameter $p=1/3$ before conditioning. The first-hit probability is $\asymp h m^{-3/2}$ by the cycle lemma and Stirling since $h\le 2K+1=o(\sqrt m)$. On the forward portion use the killed walk on positive heights with steps $+2,-1$, and on the reverse portion force the first reverse step $+1$, then use steps $+1,-2$. Both have mean zero. Use the weight $W(y)=y+C$ at either end for large fixed $C$. It is harmonic before killing. The initial weights are $h+C$ and $1+C$. For a middle segment of length $\asymp m$ the positive transition probability between positive heights $y,z$ is $O((y+1)(z+1)m^{-3/2})$. Split into thirds, use the binomial maximum in the middle and survival $O((y+1)/\sqrt m)$ and $O((z+1)/\sqrt m)$ on the outside. For either centered walk, exit from $(0,\lfloor\sqrt m\rfloor)$ overshoots by at most one. Stopping the height plus one bounds upper exit probability by $O((y+1)/\sqrt m)$ and stopping the square minus twice elapsed time bounds expected exit time by $O((y+1)\sqrt m)$, which proves the survival estimate. Discard middle phases by absolute values. Dividing by the first-hit probability now bounds the Fourier coefficient by a constant times the product of the two weighted norms.

The pair and cluster bounds of section 3 there apply on both ends. For the forward pair the mixed endpoint is $y+1$, both orders survive for $y\ge2$ and the first downward move is killed at 1. For a forward cluster use the buffer immediately *before* its nearly constant phase segment, rather than after its five oscillating bits. The same binomial maximum and weight ratios apply. In either orientation the buffer and segment fit by increasing the fixed separation $G$. Thus with $P$ charged clusters and $J$ nonzero errors,
$$
 |\Phi(u)|\ll \exp(-.631P-10^{-6}J).
$$
Using the section 4 description count with weights $1/(S\ln v)$ gives
$$
 \sum_{0<|u|\le2^{3K}}|\Phi(u)|\ll\exp((1/S-.631)B)\ll X^{-.001}.
$$
Indeed every nonzero frequency has an error inside each trimmed block. An uncharged cluster reaching that interior has length $\gg v/G$ even for the smaller forward trim. The geometric series in the description count are uniform since $S$ stays bounded above and away from zero. Finally the same two interval convolutions with smoothing width $\lfloor R2^{-K/2}\rfloor$ give the claim.

This estimate controls the two tails in [the primitive character test](primitive_trace.md) on a finer scale. No conclusion about the sign at the individual residue follows.
