# Exact degree of the exceptional polynomial on orbit samples

This is an unconditional result about the tree height in [the all-prime estimate](all_tree.md). It identifies a quantitative target for [Theorem A in the OpenAI Vojta manuscript](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L253-L268) and rules out a general version of that target. The reported theorem permits an unspecified exceptional set in each fixed dimension. I have not audited its proof. Nothing below assumes a bound on that set.

## Result

Write $a=2/3$, $b=\log_2 3$, $\alpha=b-1$ and use binary logs. Let
$$
 d_0=7,\quad w_i=d_i\bmod2,\quad 2d_{i+1}=3d_i+w_i,\quad
 x_i=d_i+1,\quad V_i=a^i x_i.
$$
Take the distinct values of $V_0,\ldots,V_N$ excluding 8 as a set $A$. Use every ordered sample of $m$ distinct elements of $A$ and form the projective point $z=[8:y_1:\ldots:y_m]$, with an additional zero vertex. Define $h_{\rm tree}$ by the lcm divided by the minimum tree product as in (4) of [the tree calculation](all_tree.md). Let $R$ count each prime above 3 dividing any difference between vertices once, as a product, using denominators cleared by $3^N$. Let $h$ be ordinary projective log height.

Call a sample exceptional here if
$$
 h_{\rm tree}(z)>\log R+.01 h(z)+.005N. \tag{1}
$$
Define $D$ as the least degree of a nonzero homogeneous polynomial vanishing on all such samples, with $D=0$ for no samples. For
$$
 m=\left\lceil1.6\sqrt{N/\log N}\right\rceil,
$$
at every sufficiently large $N$, writing $M=|A|$,
$$
 \boxed{\quad M\ge N/3\quad\Longrightarrow\quad D=M-m+1.\quad} \tag{2}
$$
In particular the high-score samples require exactly the same degree as **all** samples. The proof also works at finite sizes under the explicit criterion below.

Since $V_{i+1}=V_i-(1-w_i)a^i/3$, we have $M=N-E_N$, where $E_N=\sum_{i<N}w_i$. At $N=3k+1$ the exact test is
$$
 3E_N\ge N\quad\Longleftrightarrow\quad D\le 2k-m+1. \tag{3}
$$
Indeed survival implies $M\le2k$ and the elementary upper bound in section 3 applies regardless of $M$. Failure gives $M\ge2k+1$, so (2) applies. A first failure gives $D=2k-m+2$. For finite (3) it suffices to pass the criterion with $M_0=2k+1$.

I do not have an independent proof of the right side. The degree test encodes the original problem exactly. In particular, a proof via (1) would need to exploit which rational points occur together on this orbit. Section 4 gives a quantitative obstruction.

## 1. Arithmetic of the score

The $m$ values may be sorted by first appearance time $i$. All lie strictly between 7 and 8, and the difference from any later one is at most $a^i$. At 2 and 3 the tree consisting of edges to zero has sums of valuations at least $\sum i$ and $-\sum i$ respectively, ignoring the helpful factor 8 at 2. At the real place go from zero to the latest value, then back in time ending at 8. The product is at most $8a^{\sum i-i_{\max}}$. Clearing denominators has no net effect by the product formula. As in the all-prime calculation,
$$
 h_{\rm tree}-\log R\ \ge\ \mathcal E-\alpha N-3,\qquad
 \mathcal E=\sum_{p>3}(W_p-1)_+\log p,\qquad h\le bN+3,
$$
where $W_p$ is the maximum sum of edge valuations on a tree. For a prime $p>3$ the $m$ selected points meeting $c_p$ residue classes already contribute at least $m-c_p$ to $W_p$, by joining each class internally. So a score $\mathcal E>.61N$ implies (1) for $N\ge1000$.

## 2. Forcing collisions while avoiding any prescribed polynomial

The following works for **any** set of $M\ge M_0\ge m$ distinct rationals integral at primes above 3. Write
$$
 C_0=1+\frac{m(m-1)}{2M_0},\qquad
 B(m,M_0)=\sum_{5\le p\le m^2}
 \max\{0,m-p-1,m-1-p+p(1-1/p)^m-C_0\}\log p,
$$
summing over primes. The finite criterion is $B(m,M_0)>.61N$ and $N\ge1000$.

Take any nonzero polynomial $P$ of total degree at most $M-m$ in the $m$ variables. Start with $m$ independent uniform draws with replacement. If the probabilities of residues modulo $p$ are $u_j$, the expected number of classes hit is $\sum_j[1-(1-u_j)^m]\le p[1-(1-1/p)^m]$ by concavity.

Repair the draws in order. In the remaining polynomial take the coefficient of its lexicographically largest monomial in the **future** variables, a nonzero univariate polynomial in the current variable of degree $d_i$. Avoid its roots and previously chosen points, keeping the current draw whenever possible. There are at most $d_i+i-1<M$ forbidden points. The future leading monomial survives, so $\sum_i d_i\le\deg P$ by tracking the lexicographically largest original monomial with variable priority from last to first. Consequently the expected number of replacements is at most
$$
 \frac{\sum_i d_i + m(m-1)/2}{M}\le C_0 .
$$
Here each new draw is independent of earlier decisions. Each replacement increases the number of occupied classes by at most one per prime. Also $c_p\le p$ deterministically. Taking expectations gives $\mathbb E\mathcal E\ge B(m,M_0)$ on repaired samples, all distinct with $P\ne0$. Thus at least one of these samples satisfies (1) when the criterion holds.

For $M_0=\lceil N/3\rceil$ and the stated $m$, we have $C_0=O(1)$. Retain primes $m<p\le m^2$. By the first three inclusion-exclusion terms the expected collision count before repair is at least $\binom m2/p-\binom m3/p^2$. Using [Mertens' first estimate](https://www.ams.org/bookstore/pspdf/gsm-160-prev.pdf#page=10) and $\sum_{p\le x}\log p=O(x)$, with partial summation for the $p^{-2}$ term,
$$
 B(m,M_0)\ge \tfrac12m^2\log m-O(m^2)=(.64+o(1))N.
$$
The leading contribution in this proof comes from primes **above** the sample size, where occupying distinct classes is individually possible.

## 3. The exact degree and a finite check

Dehomogenizing a nonzero homogeneous polynomial at the first coordinate 8 leaves a nonzero polynomial. Section 2 proves the lower bound in (2). For the upper bound take $F(X)=\prod_{y\in A}(X-y)$. Its divided difference
$$
 \sum_{i=1}^m \frac{F(y_i)}{\prod_{j\ne i}(y_i-y_j)}
$$
is a polynomial of degree $M-m+1$ for $M\ge m$. Indeed the numerator after clearing the Vandermonde is alternating and hence divisible by the Vandermonde. The coefficient of the highest power $y_1^{M-m+1}$ is one by letting $y_1$ tend to infinity with the others fixed. It vanishes on all samples. Homogenize with the first coordinate divided by 8. For $M<m$ there are no samples.

At $N=10^6$ choose $m=460$. [Integer bounds](check_tree_degree.py) give $B\ge643206$ bits for $M_0=666667$ and $B\ge639623$ for $M_0=500499$. The program uses five inclusion-exclusion terms, rounds down and uses $\log_2(1+x)\ge x$ for $0\le x\le1$. The [direct check](check.py) gives $M=500499$, so $D=500040$ at this horizon. A first failure here would require $D=666208$. This experiment checks the finite inequalities and the prefix count, with the degree deduced by the proof.

## 4. Why a general bound on the exceptional degree cannot work

Keep the actual orbit, anchor 8, $m$ as in (2), times $i_j=j\lfloor N/m\rfloor$ and $H=\lfloor .002N/m\rfloor$. Consider rational points with coordinates
$$
 y_j=a^{i_j}(x_{i_j}+c_j),\qquad 2^H\le c_j<2^{H+1},
 \qquad x_{i_j}+c_j\equiv1\pmod6.
$$
They need not be orbit samples. They have exact orders $i_j,-i_j$ at 2 and 3. They are strictly decreasing and in $(7,8)$ for large $N$, since $V_i$ decreases, the perturbations decrease and the first perturbation tends to zero. Their mutual differences for $j<l$ are at most $2^{H+2}a^{i_j}$. Thus the real product bound in section 1 loses at most $m(H+2)\le(.002+o(1))N$ bits. Height is still at most $bN+3$, and $\mathcal E>.61N$ still implies (1) for large $N$.

Each coordinate has an independent menu of at least $L=\lfloor 2^H/6\rfloor$ choices. Modulo $p>3$ the menu is an arithmetic progression of invertible step, so each class probability differs from $1/p$ by at most $1/L$. The expected number of occupied classes differs from the uniform independent model by at most $pm/L$ by telescoping products of avoidance probabilities. Avoiding any polynomial of degree below $L$ now requires at most one expected replacement by the argument of section 2, since distinctness is automatic. The total additional loss from approximate uniformity for primes through $m^2$ is $O(m^5/L)=o(1)$. Again some sample off the polynomial has score above $.61N$.

Therefore even on these exponentially close perturbations of actual orbit coordinates the exceptional degree for (1) is at least $2^{(.002+o(1))N/m}$. This exceeds every polynomial in $N$. The obstacle applies to using size and divisibility alone, leaving open an argument using the exact recurrence. Neither this obstruction nor (2) contradicts the fixed-dimension Vojta theorem.
