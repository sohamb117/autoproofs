# Uniform mixing across intermediate conductors

The [triple argument](cubic_trace.md) can be made uniform over all conductor levels, including in the infinite conditioned walk. The result concerns multiplicative products, not the individual first-hit decision. All the arguments here use elementary Fourier analysis and counting.

## The first-hit distribution

Use the notation $A_N,M_N,H$ from the triple argument. Take the probability $\mu_N$ uniform on $A_N$, and project onto odd residues modulo $2^j$ for $4\le j\le N$. Denote the point probabilities by $p_j(u)$. Character coefficients are expectations, with no extra normalization. Write
$$
 \alpha=H/2-1/4,\qquad \beta=3H/2-5/4>0.
$$
Uniformly in $N,j$,
$$
 \max_u p_j(u)\ll (j+1)^{3/2}2^{-Hj},\qquad
 \max_{\operatorname{cond}(\chi)=2^j}|\widehat\mu_N(\chi)|
 \ll (j+1)^{5/4}2^{-\alpha j}.
$$

To see the first estimate, after 1110 use independent bits with probability $1/3$ of one. Let $P(m,h)$ be the probability of first reaching height zero from $h$ after exactly $m$ further steps. For $m,h>0$ the ordered-forest count gives
$$
 P(m,h)=\frac hm\Pr\left(\operatorname{Bin}(m,1/3)=(m-h)/3\right).
$$
Infeasible counts give zero. Use $P(0,0)=1$, with other initial or terminal zeros giving zero. By Stirling's bounds $P(m,h)\ll(h+1)(m+1)^{-3/2}$, and $P(N-4,6)\gg(N-3)^{-3/2}$ for the admissible $N$. All first-hit words of length $N$ have identical weight. For a valid length-$j$ prefix at height $h$, this gives
$$
 p_j(u)=2^{-H(j-4)}2^{-(h-6)/3}
       \frac{P(N-j,h)}{P(N-4,6)}.
$$
The factor $(h+1)2^{-h/3}$ is bounded, and $(N-3)/(N-j+1)\le j+1$. This proves the estimate.

For the second bound, split the $j$-letter prefixes at $L=\lceil j/2\rceil$. Group by height at the split. Within each group, for each fixed suffix the weight is independent of the prefix, since both endpoint height and feasibility from the split depend only on the suffix and split height. The matrix in the [primitive character estimate](cubic_trace.md) has norm at most $2^{L/2}$ here, using the full Fourier matrix modulo $2^{j-L}$ without any assumption on the final bits. Apply the norm bound to the row vector of ones and the column vector of weights. The product of their Euclidean norms equals the square root of the total squared mass in that group. There are at most $2j+2$ heights. Thus
$$
 |\widehat\mu_N(\chi)|\le
 2^{L/2}\sqrt{(2j+2)\sum_u p_j(u)^2}.
$$
For $j<8$ simply enlarge the constant. For larger $j$ the split is after 1110, as needed. Use $\sum p_j^2\le\max p_j$.

## A continuous density for three independent copies

Parseval on the odd residues gives
$$
 \sum_{\operatorname{cond}(\chi)=2^j}|\widehat\mu_N(\chi)|^3
 \le \max_{\operatorname{cond}(\chi)=2^j}|\widehat\mu_N(\chi)|
       \cdot 2^{j-1}\sum_u p_j(u)^2
 \ll (j+1)^{11/4}2^{-\beta j}.
$$
In particular, at any odd $b$, the normalized density of the product of three independent residues differs from its projection to level $l$ by at most $O((l+1)^{11/4}2^{-\beta l})$, uniformly for $N\ge l\ge4$. Normalization here means multiplying an individual probability by the number of odd residues at that level. The estimate follows by Fourier inversion and summing the geometric tail.

As $N$ tends to infinity through the admissible lengths, the probability of each fixed live prefix converges to
$$
 p_{\infty,j}(u)=2^{-H(j-4)}2^{-(h-6)/3}\frac h6 .
$$
Indeed the two fixed-height binomial point probabilities in the ratio above are asymptotic to the same constant times $N^{-1/2}$ by Stirling. Absorbed prefixes have limiting mass zero. These consistent prefix probabilities specify a measure $\mu_\infty$ on odd 2-adic integers. Equivalently run the walk from height 6 after 1110, choosing a one with probability $(h+2)/(3h)$ and a zero with probability $2(h-1)/(3h)$ at height $h>0$. The transition factors telescope to the displayed probabilities.

The threefold multiplicative convolution of $\mu_\infty$ has a continuous density relative to normalized Haar measure on the odd units. Its character series converges absolutely. The normalized finite densities, lifted as functions constant on each residue class modulo $2^N$, converge uniformly to this density by the tail bound and convergence at fixed levels. The density is Hölder continuous of every order less than $\beta\approx0.12744$ in the 2-adic metric.

## Why support of the product cannot decide survival

The individual support contains 7 exactly when every prefix survives. But the threefold product support contains elements whose cube roots fail at the earliest possible time after 1110. For example, take $N=10$, where the sole first-hit residue $r$ has word 1110000000. In the group of residues $7\pmod{16}$ choose factors $a=17r$, $b=17r$, $c=17^{-2}r$ modulo 1024. They all differ from $r$, all have the same four opening bits, and none can have failed yet since 10 is the earliest possible failure. Each can be extended indefinitely by ones. Their product is $r^3\pmod{1024}$. The cube root of the resulting product in the odd 2-adic units fails at 10. Thus membership of a cube in the triple support does not force survival of its root. The exact signed count modulo three is information that the limiting support alone discards.
