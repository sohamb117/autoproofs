# The critical tilt, stopped at the first failure

Write $w_0=d\bmod2$, $T(d)=\lceil3d/2\rceil$, $E_j(d)=\sum_{i<j}(T^i(d)\bmod2)$, $B_j=3E_j-j$, $\tau=\inf\{j:B_j=-1\}$. The desired input is $d=7$. This revisits [the prime test](prime_bridge.md) with the proposed weights.

## A pointwise restriction that matters

The multiplier $a=3$ gives $7a=21$, with iterates $21,32,48,72,108,162,243$. The balance first goes negative at 4. For $a\equiv-21^{-1}\pmod{2^n}$, $T(7a)$ is divisible by $2^{n-1}$, so the first $n$ parities are one odd followed by evens. For $n\ge4$ this produces a deficit at $n$, but the first failure is still at 4. To target a **late first failure** $n=3k+1$, use $k$ odd terms followed by $2k+1$ even terms. The inverse parity map gives an odd residue $7a$ realizing this word, and division by 7 modulo $2^n$ gives $a$. Even $a\equiv1\pmod{16}$ can be imposed by using the opening 1110 and a forest as in [the first-hit test](primitive_trace.md). No claim below is uniform in $a$.

## Which optimization?

For weights $A=1+s$ on even and $B=1-s$ on odd inputs, $G=(A^2B)^{1/3}$ and $R=\sqrt{1+s^2}$. The mean weight per bit is one, and $W_j=A^{j-E_j} B^{E_j}$. The threshold $G$ is maximized by $s=1/3$. The ratio $G/R$ is maximized by $s=3-2\sqrt2$, by differentiation. These are different objectives.

| Rule | $\ln G$ | Late exponential margin using $X=2^{\lfloor n/40\rfloor}$ and $e^{n/128}$ |
|---|---:|---:|
| $8/7,6/7$ | 0.037637 | 0.011059 |
| $4/3,2/3$ | 0.056633 | −0.012524 |
| $4/3,2/3$ stopped | 0.056633 | 0.011840 |

The late margin is $\ln G-\ln R_*-(\ln2)/80-1/128$, with $R_*=R$ before stopping and $R_*=\sqrt G$ after. A negative margin means the proposed upper estimate alone does not imply survival by that comparison. It does not mean the actual prime sums violate the estimate.

## Stopping repairs the second moment

Use the critical tilt, so $G=(32/27)^{1/3}$, $W_j=G^j2^{-B_j/3}$ and set $V_j=W_{\min(j,\tau)}$. The difference
$$
 D_j=V_j-V_{j-1}=\mathbf1_{\tau\ge j}(-1)^{T^{j-1}(d)}W_{j-1}/3
$$
still changes sign under $d\mapsto d+2^{j-1}$ because the stopping decision through $j-1$ depends only on earlier bits. In particular for $j\ge3$ the character expansion on odd residues is primitive modulo $2^j$. In the original real product the new three cell values before stopping are $2,0,1$.

On odd seeds modulo $2^j$, the first bit is odd and all remaining bits are independent fair bits. On the active set $W_{j-1}\le G^{j-1}$ and the mean of the unstopped $W_{j-1}$ is $2/3$ for $j\ge2$. Therefore
$$
 \mathbb E D_j^2\le (2/27)G^{j-1}.
$$
In fact this is $O(G^{j-1}j^{-3/2})$. Under the tilted law conditional on the first odd bit, subsequent bits have odd probability $1/3$. Put $H=1+B$. Changing measure once gives the exact expression
$$
 \mathbb E D_j^2=(2/27)G^{j-1}\sum_{h\ge1}2^{(1-h)/3}
 \Pr_{\rm tilt}(\tau\ge j,H_{j-1}=h\mid w_0=1).
$$
The probability inside is $O(h^2 j^{-3/2})$. Indeed from height $h$ take $m=h+3h^2$ further steps. First hitting zero at exactly $m$ has probability at least a constant times $h^{-2}$ by the [forest formula](all_levels.md) and Stirling, since the binomial count $h^2$ is within one standard deviation of its mean. From height 3 after the first odd bit the probability of first hitting at $j-2+m$ is $O(j^{-3/2})$ by the same formula. Apply the Markov property. Summation proves the refinement.

## A sufficient estimate at the identity only

For candidate $n\ge640$, take $X=2^{\lfloor n/40\rfloor}$, $m=\lfloor n/8\rfloor$, $m<j\le n$. The new unanswered inequality is
$$
 \sum_{d<X,\ d\ \mathrm{odd}}\Lambda(d)D_j(d)\le e^{n/128}\sqrt X\, G^{j/2}. \tag{1}
$$
For a first failure of 7 at $n$, $V_n(7)=2^{1/3}G^n$. The sum weighted by $\Lambda$ of the nonnegative $V_n$ includes $(\ln7)V_n(7)$. But (1) and $V_m\le2^{1/3}G^m$ bound that sum divided by $G^n$ by
$$
 0.012 n e^{-0.0322n}+36 e^{-0.01183n}<0.019.
$$
This is a contradiction. The first exponent uses $7\ln G/8-\ln2/40>0.0322$, and $1/(1-G^{-1/2})<36$. At other multipliers replace $D_j(d)$ by $D_j(ad)$. Character orthogonality and GRH as in [the earlier argument](prime_bridge.md) bound the mean square over odd $a$ by $O(Xn^4 G^j j^{-3/2})$. This cannot yield (1) for $a=1$ directly. Even at $a=1$ the proposed estimate constrains every odd prime below $X$. The [separate weighted test](primitive_trace.md) isolates 7 more sharply.

## Checks

[The C++ comparison](tilt.cpp) scans all 81 candidate lengths from 640 to 880 using the same prime powers, prime weights and trajectories for all three tests. Run `c++ -std=c++17 -O3 tilt.cpp -o /tmp/ah-tilt && /tmp/ah-tilt 22`. The largest observed absolute sums divided by $\sqrt X R_*^j$ were 1.685854, 0.514615 and 0.562458 respectively. Those denominators differ. In particular the raw critical test having the smallest number does not give it the best theoretical margin. See [the output](tilt.out). The cancellation identity is exact, but the scan uses floating point.

[The exact small checks](check_tilt.py) cover the adversarial residues through selected lengths up to 1000 and the sign flip and second-moment inequality on every odd residue through level 14.
