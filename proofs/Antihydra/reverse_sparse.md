# A superpolynomial error bound for exact first-failure intervals

This argument combines the [reverse first-hit proof](reverse_gaps.md) with the scale method of [the separation estimate](merged.md). The new arithmetic step is at the real place, with the low 2-adic valuation protecting the vector from every exceptional subsum. No conjectural hypotheses are used. This is an asymptotic result and does not decide the status of multiplier one.

## Result

Keep the definitions of the reverse first-hit proof. Fix a surviving word of length $L$, final height $1\le h\le m/100$, and $k=(m-h)/3$ integral. For a representative $d_*$ of that word and odd $b$, let $A$ consist of the $z\bmod Q=2^m$ for which $d_*+2^L b z$ first reaches zero height at $N=L+m$ under $T(d)=\lceil 3d/2\rceil$ with initial height one and increments $3(d\bmod2)-1$. Put
$$
 K=\lfloor m^{.202}\rfloor,\qquad D(m)=\exp(-.0004\ln m\ln\ln m).
$$
For every circular interval of length $R\ge Q2^{-K}$ one has uniformly
$$
 |A\cap I|=\frac hm\binom mk\frac RQ(1+O(D(m))).
$$
This improves both the exponent .2 and the error $O(m^{-.006})$ of the all-horizon statement. The [larger exponent for most horizons](two_ends.md) has exceptional horizons.

More generally write $\Phi(u)$ for the mean of $\exp(2\pi iuz/Q)$ over $A$. Then
$$
 \sum_{a=1}^{2^{3K+2}-1}\ \max_{u\bmod Q,\ u\equiv a\bmod 2^{3K+2}} |\Phi(u)|=O(D(m)).
 \tag{1}
$$
Thus even a nonnegative test function with at most one Fourier frequency in each of these classes and only the constant in the zero class has mean over $A$ within relative error $O(D(m))$ of its full mean. This follows by bounding every Fourier coefficient by the constant term. With $d_*=b=7$ this tests multipliers $1+2^L z$ when the given prefix of seven survives.

## Reverse integers and a scale lemma

Write $[\,]_{2^s}$ for the centered representative and set
$$
 t_s=[-u b^{-1}3^{-L-m+s-1}]_{2^s},\qquad
 t_{s+1}=3t_s+2^s c_s.
$$
Here $1\le s<m$, $|c_s|\le2$, and $c_s=e_{m-s-1}$ in the earlier proof. If $v_2(u)<r$ then $v_2(t_r)<r$. This is automatic for $r\ge4K+10$ and any frequency in (1).

Consider $r$ increasing by factors of four. At each $r$ allow **any** integer trajectory of this recurrence on $[r,4r]$ with $|t_s|\le2^{s-1}$, $v_2(t_r)<r$ and $|c_s|\le2$. Call a scale sparse if for some such trajectory its nonzero errors can be partitioned into at most $d$ nonempty groups, each supported on indices of diameter at most $3r/(100d)$. For an integer $d\ge1$ there are at most
$$
 O\left((d+1)^{17}(32\mathrm e)^d\right) \tag{2}
$$
sparse scales, uniformly in the starting scale. An empty error word is impossible since $3^{3r}>2^{4r}$ and $t_r\ne0$.

To prove (2), assign each group by its first index $r+j$ to the bin containing $j/(3r)$ among $8d$ equal bins of $[0,1)$. Combine groups assigned to the same bin. For a nonempty bin with left endpoint $l_i$, the associated indices have normalized offsets in $[l_i,h_i]$ with $h_i=l_i+1/(8d)+1/(100d)$. Use a vector of dimension $n$ equal to one plus the number of nonempty bins,
$$
 X_0=3t_r,\qquad X_i=2^r\sum_{j\text{ assigned to }i} c_{r+j}(2/3)^j .
$$
The total sum is $3t_{4r}/3^{3r}$. Every subsum containing $X_0$ is nonzero by its unique lowest valuation at 2. Every other nonempty subsum is nonzero by the unique lowest valuation at 3, since the nonzero errors are units at 3.

Apply [Evertse and Ferretti, Theorem 1.2 and (1.7), p. 516](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4) with the sum replacing coordinate zero **at infinity** and coordinate forms everywhere else. Write $B=\log_2 3$, $\alpha=B-1$. For $r\ge300n$ the following upper bounds apply to the log absolute values in bits divided by $r$.

| Index | Infinity | 2 | 3 |
|---|---:|---:|---:|
| 0 | $1-3\alpha+.01$ | 0 | 0 |
| $i>0$ | $1-3\alpha l_i+.01/n$ | $-1-3l_i$ | $3B h_i$ |

The geometric sum at infinity needs a factor at most 6. The sum of table entries $S$ is at most
$$
 1-3\alpha+.02+3B(.125+.01)<-.09.
$$
Subtract the mean of each column and divide by 8. The weights satisfy the normalization since the column maxima before centering sum to at most $1.01+3B(1+.01)$ and $S\ge-1$. All other places have norm at most one. At parameter $Q'=2^{8r}$ the twisted height is at most $2^{rS/n}<(Q')^{-1/(100n)}$. The distinguished subspace is excluded by the subsums above. As in the separation argument, each choice of bins therefore costs $O((d+1)^{16}4^{d+1})$ scales, including the small initial range. There are at most $(d+1)\binom{8d}d\le(d+1)(8\mathrm e)^d$ choices. This proves (2).

## Turning the scale lemma into Fourier decay

Use the same reverse blocks as [sections 1–4 of the earlier proof](reverse_gaps.md), starting at $s_0=4K+10$, $s_{j+1}=\lceil2.72s_j\rceil$ while $s_{j+1}\le m/3$. Write $s_*$ for the final endpoint. The number of blocks is $O(\ln m)$ and $s_*\asymp m$. Group nonzero errors in each block into clusters with consecutive gaps at most the fixed $G$ there. Write $J$ for total nonzero errors and $P$ for clusters charged away from the block boundaries. At most two clusters per block are uncharged. The earlier norm argument gives
$$
 |\Phi(u)|\ll \exp(-.631P-10^{-6}J).
$$
The proof uses only $K=o(m)$ and the choice of blocks. It does not require $K=m^{.2}$ for this inequality.

First reserve $.004P+0.5\cdot10^{-6}J$. If $J>(\ln m)^2$ this already exceeds $.0004\ln m\ln\ln m$ for sufficiently large $m$. Otherwise every cluster has diameter at most $G(\ln m)^2$. Set $d=\lfloor.21\ln\ln m\rfloor$, and take the complete intervals $[r,4r)$ with $r=4^j s_0$ and $4r\le s_*$. There are $(.798/\ln4+o(1))\ln m$ such intervals. By (2) only $o(\ln m)$ are sparse because $.21\ln(32\mathrm e)<1$. Each nonsparse interval must meet more than $d$ clusters, since $G(\ln m)^2<3s_0/(100d)$ eventually. Restrictions of clusters to an interval are allowed as groups. Splitting at the new boundaries adds at most one piece per boundary, and the uncharged clusters cost only $O(\ln m)$. Therefore
$$
 P\ge(.21\cdot.798/\ln4-o(1))\ln m\ln\ln m,
$$
so the reserved exponent again exceeds $.0004\ln m\ln\ln m$.

For completeness, take one frequency attaining each maximum in (1). For the remaining exponent use Hölder with weights $\theta_j=1/(S_*\ln s_{j+1})$ where
$$
 S_*=\sum_j1/\ln s_{j+1}\longrightarrow
 \ln(1/.202)/\ln 2.72>1/.627.
$$
Within each block the trimmed error code is injective on these frequencies together with zero, since they are distinct modulo $2^{3K+2}$. In the single-block count of the earlier proof use $c=.627S_*>1$ and $a=.5\cdot10^{-6} S_*>0$. With $v=s_{j+1}$ a charged cluster of length $l$ costs at most $v^{1-c}4^l G^{l-1} v^{-al}$ after summing descriptions, and an uncharged one costs at most $(2G+2)4^l G^{l-1}v^{-al}$. Both sums over lengths tend to zero. Some cluster must reach the trimmed interior by injectivity against zero. If uncharged it has length $\gg v/G$, giving faster than polynomial decay. Mark one such interior cluster and sum the two geometric series for the other clusters. The resulting block sum is $O(v^{1-c})$. Hölder now bounds the sum of $\exp(-.627P-.5\cdot10^{-6}J)$ by $O(1)$ since the weights sum to one. Restoring the reserved factor proves (1). The interval smoothing of the earlier proof costs $O(2^{-K/2})=o(D(m))$ and gives the claimed interval formula.

## What this cannot settle

The estimate still requires an interval containing exponentially many residues. For an individual multiplier the remaining frequencies can accumulate, and the first-failure set has exponentially small density. Equation (1) limits which Fourier tests could isolate seven. It does not show that seven avoids that set.

## Consequence for tests centered on multiplier one

Let $f\ge0$ have positive mean on $\mathbb Z/Q$, and suppose its Fourier support has no nonzero multiple of $2^{3K+2}$. Write $M$ for the largest number of its frequencies in any one nonzero class modulo $2^{3K+2}$. Then
$$
 \left|\frac{\mathbb E_A f}{\mathbb E f}-1\right|\ll M D(m).
$$
Indeed the triangle inequality costs at most $M$ times the sum in (1) after division by the mean. In particular if $f(0)>0$ and $f$ vanishes on $A$, then $M\gg\exp(.0004\ln m\ln\ln m)$. No test with at most polynomially many frequencies per class can separate the distinguished point this way, even if its frequencies are spread across the entire dual group. If the zero class contains other frequencies this conclusion need not follow. In particular the point mass at zero does not satisfy that restriction.

[Finite checks](check_reverse_sparse.py) verify the numerical margins and the grouped recurrence on 4,382 examples with integer arithmetic. The earlier [code checks](check_reverse_gaps.py) cover injectivity on small blocks and the scalar inequalities used by the contraction estimate.
