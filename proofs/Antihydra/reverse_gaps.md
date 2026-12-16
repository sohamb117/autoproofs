# Fixing a fifth root of the remaining length in high bits at every horizon

Research draft for independent review. The new estimate supersedes the density-one result in [multiplier_gaps.md](multiplier_gaps.md) and improves the interval scale in [additive.md](additive.md). The proof uses the elementary rational-base recursion, the critical tilt, and killing the walk at zero. It needs no unproved number theory input. The connection to the earlier GRH test is at the end.

## Statement

Use $T(d)=\lceil3d/2\rceil$, $w_i=T^i(d)\bmod2$. Start at height one and add $3w_i-1$ per step. Fix **any** surviving prefix of length $L$ and height $1\le h\le m/100$, with $m$ remaining steps and $k=(m-h)/3$ integral. Write $N=L+m$, $Q=2^m$. Choose one representative $d_*$ of the prefix and any odd integer $b$. Let $A$ be the $z\bmod Q$ such that
$$
 d=d_*+2^L b z
$$
first reaches height zero at time $N$. Here the walk continues from the given prefix, and $T$ is applied to its starting integer $d$. Put $K=\lfloor m^{1/5}\rfloor$.

Uniformly as $m\to\infty$, every circular interval $I$ of length $R\ge Q2^{-K}$ satisfies
$$
 \boxed{ |A\cap I|=\frac h m\binom m k\frac RQ\left(1+O(m^{-.006})\right). } \tag{1}
$$
Odd-step progressions are included by varying $b$ and the representative. For example, take $d_*=b=7$ if seven has survived $L$ steps. Then the multipliers $a=1+2^L z$ are fixed to agree with 1 in the low $L$ bits. Every choice of their top $K$ bits in $[0,2^N)$ occurs with the predicted relative frequency among exact first failures. At the lower end take $1\le z\le 2^{m-K}$ to exclude multiplier 1 explicitly. The agreement and the upper bound $a\le1+2^{N-K}$ hold simultaneously. The prefix condition always permits $L\le(m/100-1)/2$ if the prefix survives.

The fifth root in the exponent improves the earlier $N^{\exp(-400)}$ saving with an exceptional set of horizons. The cutoff implicit in (1) is extremely large. There is no contradiction with a first failure at multiplier 1 or with its absence.

## 1. Inversion and reversal

The parity word of length $s$ is in bijection with residues modulo $2^s$, by the inverse rule
$$
 d\equiv-\sum_{i<s}2^i3^{-i-1}w_i\pmod{2^s}.
$$
Indeed reducing modulo two reads the first bit, and applying $T$ removes it. Write $v_i=w_{L+i}$ for the remaining word. Under uniform choice in $A$ it has the law of independent bits with $\Pr(v_i=1)=p=k/m\in[.33,1/3)$, conditioned to hit zero for the first time at the end. The count is $|A|=(h/m)\binom mk$ by the cycle lemma applied to reversed steps $1-3v_i\le1$ of sum $h$ with strictly positive partial sums. In particular the conditioning probability is $\asymp h/m^{3/2}$ by Stirling at the binomial mean.

For $\Phi(u)=|A|^{-1}\sum_{z\in A}\exp(2\pi\mathrm i uz/Q)$ the bit phase, ignoring a constant phase, is $\exp(2\pi\mathrm i\sum_{i<m} v_i x_i)$ where
$$
 x_i=\frac{[-u b^{-1}3^{-L-i-1}]_{2^{m-i}}}{2^{m-i}}\in[-1/2,1/2),\qquad
 e_i=2x_i-3x_{i+1}\in\{-2,-1,0,1,2\}.
$$
Brackets denote the centered representative. All the estimates will be uniform in the common odd unit $-b^{-1}3^{-L-1}$. The $e_i$ are errors of the frequency recursion, unrelated to the bits $v_i$.

**Injective blocks at every horizon.** Put $s_0=4K+10$, $s_{j+1}=\lceil2.72s_j\rceil$, using every successive pair with $s_{j+1}\le m/3$. Use the disjoint blocks of error indices
$$
 m-s_{j+1}\le i<m-s_j.
$$
On each block separately the errors determine $u$ among all $|u|\le2^{3K}$. In fact for $t_i=2^{m-i}x_i$, equal errors imply $\Delta t_{m-s_{j+1}}=3^{s_{j+1}-s_j}\Delta t_{m-s_j}$. The left side has magnitude below $2^{s_{j+1}}$ whereas $3^{s_{j+1}-s_j}>2^{s_{j+1}}$ since $1.72\log_2 3>2.72$. Thus both differences vanish and the frequencies agree modulo $2^{s_j}$. This proves injectivity, including the zero word. Placing the blocks at the **end** of the word made this argument possible.

## 2. Reversal without a polynomial loss

Run the walk backwards, starting at zero. A zero bit gives $+1$ with probability $1-p$ and a one gives $-2$ with probability $p$. The first reverse step must be $+1$, and thereafter kill on reaching a nonpositive height. Put $\mu=1-3p=h/m$. Let $0<\rho<1$ be the positive solution to $(1-p)\rho^2=p(1+\rho)$. Then $(1-p)\rho+p\rho^{-2}=1$ and $1-\rho\asymp\mu$ uniformly, by subtraction at 1. Use the weight
$$
 W(y)=\frac{1-\rho^{y+C}}{1-\rho}
$$
for $y\ge-1$, with a sufficiently large fixed positive integer $C$ chosen below. This is harmonic before killing. Use the operator norm $\max_y\sum_{z>0}|M(y,z)| W(z)/W(y)$ for matrices on positive heights. Each step with any unit complex phases has norm at most one. The weight is increasing, with $W(y)\asymp_C\min(y+1,1/\mu)$ for positive $y$. Ratios for bounded height changes are at most $1+|z-y|/C$ for $z>y>0$ by the decreasing increments of $W$.

For any product of phased matrices on an initial reverse stretch starting just after step one and ending before half time, its norm bounds $|\Phi(u)|$ up to an absolute constant depending on $C$. To check this, a remaining positive bridge of length at least $m/2$ from $y$ to $h$ has probability at most
$$
 O\left(\min(1,(y+1)(\mu+m^{-1/2}))\,m^{-1/2}\min(1,h/\sqrt m)\right)
 \ll W(y) h m^{-3/2}. \tag{2}
$$
Split the bridge into thirds. The middle transitions cost $O(m^{-1/2})$ by maximum binomial mass. Reverse the final third from $h$. Its negative drift walk is dominated by the centered forward walk via common uniform random variables. The two outer factors in (2) bound survival on the respective thirds.

For details on these factors, exit the reverse walk from $(0,R)$ where $R=\lfloor\min(\sqrt m,1/\mu)\rfloor$. If $y\ge R$ the estimate is immediate. The harmonic function $1-\rho^{y+1}$, nonnegative at both lower exit possibilities, bounds the upper exit probability by $O((y+1)/R)$. The conditional mean increase of the square before exit is at least one, so the expected exit time is $O(1+R(y+1))$ by stopping at exit. These stopping arguments are justified by bounded stopped positions and the geometric tail obtained by repeating $R$ upward steps. Markov's inequality bounds failure to exit within the third. For the centered forward walk use $R=\lfloor\sqrt m\rfloor$, harmonic function $y$, lower exit zero, upper exit at most $R+1$, and the same square argument. This proves (2), including the last comparison by separating $h\le\sqrt m$ and $h>\sqrt m$. Divide by the conditioning probability and note $W(1)\le C+1$.

## 3. Two forms of contraction

Let $J$ be the number of nonzero errors in the union of our blocks. Every pair of adjacent bits in this region gives a two-step matrix with norm at most $\exp(-\|x_i-x_{i+1}\|^2/2)$, where $\|\cdot\|$ is distance to integers. At height $y\ge3$ the mixed orders both reach $y-1$. Their combined absolute contribution loses $2p(1-p)(1-\cos(\pi\|x_i-x_{i+1}\|))W(y-1)/W(y)$, at least $\|x_i-x_{i+1}\|^2/2$ by $1-\cos(\pi z)\ge4z^2$ on $[0,1/2]$. At heights 1 or 2 the first down step is killed, losing at least $p/2$ by harmonicity for $C\ge5$. Since $3(x_i-x_{i+1})=x_i+e_i$, we have $|x_i|\le3\|x_i-x_{i+1}\|$. Hence
$$
 J\le\sum_i e_i^2\le25\sum_i x_i^2\le225\sum_i\|x_i-x_{i+1}\|^2
$$
with the last two sums extended to include successors of the block indices. Choose the heavier parity of pair starts. The pairs are disjoint, so $|\Phi(u)|\ll\exp(-J/900)$.

For the stronger bound fix a large constant $G$. In each block group successive nonzero errors into clusters, starting a new cluster when the gap exceeds $G$. Charge a cluster if its first index is at least $G$ positions from both ends of its block. Write $P$ for the total number charged. We claim $|\Phi(u)|\ll .531^P$.

A charged start $i$ has $G$ preceding zero errors, so $x_i$ is arbitrarily small for large $G$ by contraction by $2/3$. Since $e_i\ne0$, $|x_{i+1}|$ is arbitrarily close to $1/3$. Put $f(z)=|1-p+p\exp(2\pi\mathrm i z)|$. Then
$$
 \prod_{j=1}^5 f(x_{i+j})<.529. \tag{3}
$$
Indeed $f$ decreases in $|z|$ up to $1/2$ and is largest at $p=.33$ in our range. The first magnitude is in $[.33332,.33335]$, the second at least $.11109$ by $3x_{j+1}\equiv2x_j\pmod1$. If the second magnitude is at most $.2$, the third is at least $.07405$. If the third is at most $.15$, the fourth is at least $.04936$. If the fourth is at most $.12$, the fifth is at least $.0329$. Use $f\le1$ after the first exceeded upper threshold. The bounds at the five lower thresholds are $.5804,.947,.9763,.9895,.9954$, respectively, while those at the three early exits are $.834,.905,.939$.

Here is how the scalar cancellation (3) passes to the absolute row sum, where endpoints may be chosen adversarially. Take $B$ bits immediately preceding the five in forward order, ending at $i$. First ignore killing and weights. Their phases can be made uniformly as close to 1 as desired by taking $G$ large after $B$. With phases exactly 1 their count has binomial law $b_B$. If the five-bit complex count coefficients are $c_j$, then $\sum|c_j|\le1$ and $|\sum c_j|<.529$. The combined count law has absolute sum at most
$$
 .529+\max_{0\le j\le5}\|b_B(\cdot-j)-b_B\|_1\le .529+10\max b_B.
$$
Unimodality gives the last inequality. Count and endpoint are equivalent for a fixed initial height. Choose $B$ to make this error below $.00025$ uniformly. The actual phases change the norm by less than $.00025$ by taking $G$ large. At a reverse starting height above $2(B+5)$ killing has no effect in these $B+5$ steps. Choose $C$ so the weight ratio increases that bound to at most $.530$.

Precede these steps in reverse time by a buffer of $T$ steps with their actual phases, all within the block. For any input height the weighted absolute contribution ending this buffer at a positive height at most $2(B+5)$ is $O((B+5)/\sqrt T)$ by the free binomial point-mass bound and a weight ratio at most 2 for sufficiently large $C$. Take $T$ making it below $.001$. All other endpoints enjoy the $.530$ bound. Finally take $G$ larger than $2(B+5+T)$ and sufficiently large for the phase approximations. These stretches are disjoint over all charged starts. This proves the claim by (2). Interpolating the two bounds with proportions $.999$ on the stronger one and $.001$ on the other gives
$$
 |\Phi(u)|\ll\exp(-.631 P-10^{-6}J).
$$

## 4. Counting and smoothing

Set $S=\sum_j 1/\ln s_{j+1}$, $\theta_j=1/(S\ln s_{j+1})$, using the blocks in section 1. The logarithmic mesh gives
$$
 S\to\frac{\ln5}{\ln 2.72},\qquad
 \#\text{blocks}\sim\frac{.8\ln m}{\ln 2.72}.
$$
Indeed the mesh spacing is $\ln 2.72+O(1/s_j)$, with first and last log scales $.2\ln m+O(1)$ and $\ln m+O(1)$. Apply Hölder to the sum of the Fourier bound over $0<|u|\le2^{3K}$ with these weights, using the counts $P_j,J_j$ of each block individually.

For a block put $s=s_{j+1}$, $a=10^{-6} S$, $c=.631 S$. Injectivity and exclusion of the zero word give
$$
 \sum_{0<|u|\le2^{3K}} s^{-cP_j-aJ_j}=O(s^{1-c}).
$$
In detail a cluster of length $v$ in number of errors has at most $4^vG^{v-1}$ descriptions once the start is chosen. A charged start has at most $s$ choices, an uncharged start at most $2G+2$. The sum of weights of descriptions of one cluster is bounded by
$$
 (s^{1-c}+2G+2)\frac{4s^{-a}}{1-4Gs^{-a}} .
$$
The boundary requires care since $a$ is small. Remove $\lfloor s/10000\rfloor$ indices at each end. The remaining subblock still has the injectivity of section 1, since $(1-1/2.72-.0002)\log_2 3>1$. Hence a nonzero frequency has a nonzero error in this interior. If its cluster is uncharged then the cluster must extend from the first $G$ positions to the interior with gaps at most $G$. Its length is $\gg s/G$. The geometric series for such a long cluster gives a term smaller than any fixed power of $1/s$. For a charged cluster the sum is $O(s^{1-c})$. Mark one such cluster or one long cluster, and sum over arbitrary sequences of other clusters on each side. The total single-cluster bound above tends uniformly to zero, so these two geometric series are bounded. This proves the block estimate.

Raising each block estimate to $\theta_j$ and multiplying gives
$$
 \sum_{0<|u|\le2^{3K}}|\Phi(u)|
 \ll\exp\big[(1/S-.631)\#\text{blocks}\big]
 =m^{-.00741\ldots+o(1)}.
$$
All powers of the constants are harmless because $\sum\theta_j=1$. To pass to an interval, put $M=\lfloor R2^{-K/2}\rfloor$. For a minorant convolve two interval indicators of lengths $R-M+1$ and $M$, divide by $M$, and place the support in $I$. For a majorant use lengths $R+M-1$ and $M$, aligning the plateau with $I$, or the constant 1 if the longer interval exceeds $Q$. Their means are $(R/Q)(1+O(2^{-K/2}))$. The Fourier coefficients relative to these means at nonzero centered frequencies are bounded by $\min(1,O(Q^2/(RM u^2)))$ by geometric summation. The tail beyond $2^{3K}$ sums to $O(2^{-K/2})$. This proves (1).

## 5. Consequences and limitation

For $d_*=b=7$ the theorem describes ordinary intervals of multipliers as well as the translate by $Q/2$ in $z$. For the [primitive character test](primitive_trace.md) with $L\ge4$, these give the two signs of its isolated first-failure signal, with the same relative precision. The [reported GRH](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean) is relevant to writing that signal using real zero ordinates. The counting proof itself is elementary.

The argument gives many actual first failures with controlled high and low bits **regardless** of whether multiplier one fails. It forbids a blanket survival claim even on the initial range $[1,1+2^{N-K}]$ with those low bits. It cannot reach the single multiplier, whose relative frequency test would need resolution $2^{-m}$. No computationally useful onset for (1) is claimed.

## 6. A constraint on a possible proof at multiplier one

There is a stronger low-frequency conclusion than (1). For any set of nonzero frequencies that are distinct and nonzero modulo $2^{3K+2}$, the bound $O(m^{-.006})$ on the sum of normalized absolute Fourier coefficients holds. The only use of the size of frequencies was to distinguish their residues modulo $2^{s_j}$, including after trimming. Thus it even bounds the sum, over nonzero classes modulo $2^{3K+2}$, of the largest coefficient in each class.

In particular for any nonnegative trigonometric polynomial on $\mathbb Z/Q$ of positive mean and spectrum in $[-2^{3K},2^{3K}]$, the mean over $A$ is its ordinary mean times $1+O(m^{-.006})$, uniformly in its shape. Indeed each coefficient is bounded by the mean by positivity. So such a weight centered at multiplier one cannot isolate survival by showing its average on exact first failures vanishes. This applies equally to its translate by half a period.

[The test script](check_reverse_gaps.py) checks 14,016 error codes, the two signs of the odd multiplier step at three small horizons, the rational trigonometric bounds, and sample harmonic and pair bounds. The small forests test the bijection and counts alone, outside the asymptotic height restriction. The test is separate from the proof of the limiting result.
