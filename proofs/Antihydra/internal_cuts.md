# Exceptional cuts are confined to finitely many affine hyperplanes independent of the endpoint

Research proof for independent review. The polynomial statement uses the classical [p-adic Subspace Theorem, Schlickewei, as in Evertse's notes, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1). The radical consequence assumes [SharpHigherABC, lines 378–392 of the MIT report](https://math.mit.edu/~drew/abc/index.html), with fixed auxiliary parameters over the rationals. The external proof has not been independently audited here.

## 1. Statement for any fixed number of groups

Put $a=2/3$, $\alpha=\log_2(3/2)$, $b=1+\alpha$, $d_0=7$, $2d_{t+1}=3d_t+w_t$, $w_t=d_t\bmod2$, and
$$
 U_t=a^t d_t,\qquad K=\lim_t U_t.
$$
Choose $m$ interior cuts $0<s_1<\cdots<s_m$ at ones ($w_{s_i}=1$) and any endpoint $N>s_m$. For nonnegative integer vectors write $|e|=\sum e_i$. For $D\ge1$ set
$$
 \Delta_D(s)=\min_{\substack{e\ne f\in\mathbb Z_{\ge0}^{m}\\ |e|,|f|\le D}}
 |(e-f)\cdot s|.
$$

**Claim.** For every fixed nonzero rational polynomial $P$ of total degree $D\ge1$ in $m+1$ variables there exists a constant $C(P)$ such that
$$
 P(U_{s_1},\ldots,U_{s_m},U_N)=0
 \quad\Longrightarrow\quad \Delta_D(s)\le C(P). \tag{1}
$$
In particular a tuple with $\Delta_D(s)>C(P)$ works for **every future endpoint simultaneously**. No lower bound on $N-s_m$ is imposed. Since $(e-f)\cdot s$ is integral, the exceptional tuples lie on finitely many affine hyperplanes in the interior cuts alone. The normals have positive and negative parts each of weight at most $D$. This applies to any fixed positive integer start with constants allowed to depend on it.

For $m=1$ the minimum is $s_1$, recovering [the pair result](pair_escape.md). For $m=2$ with $s_1\to\infty$, the only potential exceptions lie on a finite list $p s_1-q s_2=c$ with $1\le q\le p\le D$. Thus $s_2/s_1\to1$ and $s_2-s_1\to\infty$ suffice for eventual avoidance, as does convergence to any fixed irrational ratio. Integer ratios with unbounded sublinear drift work as well. The claim says nothing adverse about a tuple lying on a listed hyperplane. It gives a necessary condition for a zero.

## 2. Real limit transcendental

Write $s_{m+1}=N$. We have
$$
 U_t=7+\tfrac13\sum_{r<t}w_r a^r,\qquad
 0<K-U_t\le a^t,\qquad
 a^{s_i}/3\le U_{s_{i+1}}-U_{s_i}\le a^{s_i}.
$$
There are infinitely many ones by divisibility at 2. The estimates need no information on their frequency.

Use the invertible linear coordinates $B_i=X_{i+1}-X_i$ for $1\le i\le m$ and $Z=X_{m+1}$. Write
$$
 P=\sum_e p_e(Z) B^e
$$
with nonzero coefficient polynomials. If $K$ is transcendental all $p_e(K)$ are nonzero. Consequently for all large $N$ the absolute values of the coefficients at $Z=U_N$ lie between fixed $c>0$ and $C<\infty$. If $\Delta_D(s)>0$, the term with smallest $e\cdot s$ has magnitude at least $c\,3^{-D}a^{e\cdot s}$. All others together have magnitude at most $C\,\#\{e\}\,a^{e\cdot s+\Delta_D(s)}$. This proves (1), including the case of a single term. Finitely many small endpoints require only an enlargement of the constant.

## 3. Real limit algebraic

Suppose there is a sequence of counterexamples with $\Delta_D(s)\to\infty$. Pass to a subsequence with $s_i/N\to r_i\in[0,1]$ for each $i$, and put $r_{m+1}=1$. **Zero and repeated limiting weights are allowed.** Since $s_1\ge\Delta_D(s)$ all indices tend to infinity. Write $x=(U_{s_1},\ldots,U_{s_m},U_N)$. Pass to a further subsequence on which every rational polynomial of degree at most $D$ is eventually zero or eventually nonzero, by countable diagonal selection.

Let $V$ be the rational vector space of polynomials of degree at most $D$ modulo those eventually zero. The kernel $I$ contains $P$. Every fixed basis represents a vector of evaluations on a sufficiently late tail, because there is a finite basis of relations. The dimension is at least two since $U_{s_1}$ tends to $K$ without reaching it. Extending scalars gives the corresponding quotient over algebraic or real coefficients, by the rational evaluation matrix on a sufficiently late tail.

Give $X^e$ weight $e\cdot r$. Among bases consisting of monomials choose minimum and maximum sums of weights $W_-,W_+$. Use a greedy minimum basis containing 1, breaking ties in order of increasing total degree. The corresponding translated monomials $(X-K{\bf1})^e$ also form a basis. Indeed the added terms occur earlier in this order, including terms that decrease only exponents at weight zero. Greedy selection already spans all such terms. Hence the maximum weight sum $W'_+$ for translated bases is at least $W_-$.

Evaluate the greedy basis on $x$. The following bases give fixed independent linear forms on its vector, with indicated upper bounds on the binary log of the product of their absolute values:
$$
\begin{array}{c|c|c}
 2 &\text{maximum monomial basis}&-N W_++o(N)\\
 3 &\text{minimum monomial basis}& b N W_-+o(N)\\
 \infty &\text{maximum translated basis}&-\alpha N W'_++o(N).
\end{array}
$$
This uses $v_2(U_t)\ge t$, $|U_t|_3\le3^t$, and the real error above. The real forms are algebraic by the case assumption. Clearing the evaluation vector to primitive integers uses only powers of three because 1 is a coordinate. This does not change the combined product. The primitive sup norm is at most $8^D3^{DN}$.

If $(W_+-W_-)+\alpha(W'_+-W_-)>0$, this product saves a fixed exponential in $N$. The Subspace Theorem puts all sufficiently late vectors in finitely many proper rational linear subspaces. A nonzero rational linear combination of the chosen basis would then vanish infinitely often, impossible by the subsequence choice. Thus both differences vanish.

**Removing the endpoint from the relation.** Every monomial outside any monomial basis has an expansion in basis elements of its own weight only. Otherwise a single basis exchange would change the weight sum. This also holds for translated monomials, since their minimum weight sum is at least $W_-$: a translated basis expanded by multilinearity has a nonzero determinant term from an ordinary basis of no larger weight. Thus the relation space $I$ after scalar extension is invariant under both
$$
 E=\sum r_iX_i\partial_i,\qquad E'=\sum r_i(X_i-K)\partial_i.
$$
Indeed the elementary expansion relations are eigenvectors and span the relation space in each coordinate system. Subtracting and taking repeated commutators with $E$ gives invariance under $\sum r_i^j\partial_i$ for $j\ge1$, since $K\ne0$. A polynomial in $r$ with no constant term taking value 1 at 1 and 0 at all other distinct weights exists by interpolation. Thus the rational operator
$$
 T=\sum_{i\in J}\partial_i,\qquad J=\{i:r_i=1\}
$$
preserves $I$. This argument takes place entirely in degree at most $D$, since all operators preserve that bound.

Use coordinates $Z=X_{m+1}$ and $Y_i=X_i-Z$ when $i\in J$, $Y_i=X_i$ otherwise, for $i\le m$. Then $T$ is differentiation in $Z$ with the $Y_i$ fixed. If the highest power of $Z$ in the rewritten $P$ is $h$, the relation $T^hP/h!$ is a nonzero rational polynomial $Q(Y)$ independent of $Z$. At the actual points every $Y_i$ has **exactly** 2-adic valuation $s_i$. This follows from $w_{s_i}=1$ and $v_2(U_N)\ge N>s_i$, even when $r_i=1$.

The valuations of the terms of $Q(Y)$ are $e\cdot s+v_2(Q_e)$ for its nonzero coefficients. They are eventually pairwise distinct since $\Delta_D(s)\to\infty$. The unique smallest one precludes a zero. This contradiction proves (1).

## 4. Consequence for the radicals of all later continuations

Take $g=m+1$ digit groups cut at the indicated positions, starting at zero. If the group starts at $l$ and ends just before $t$, define
$$
 C(l,t)=\sum_{l\le h<t}w_h2^{h-l}3^{t-1-h}.
$$
Write $C_1,\ldots,C_g$ for these coefficients. Let $J_0$ be the last one before $N$ and $v=d_N/3^{N-1-J_0}\in\mathbb Z$. For fixed $g\ge2$ and $\epsilon>0$ there are constants $D\ge1,C,H_0$ such that
$$
 \boxed{\quad\Delta_D(s)>C \quad\Longrightarrow\quad
 2^Nv\le H_0\,\operatorname{rad}\big(42v\prod_{i=1}^g C_i\big)^{1+\epsilon}
 \quad\text{for every }N>s_m.\quad}
$$

Indeed use the positive entries $7,U_{s_1}-7,\ldots,U_N-U_{s_m}$ and their negative sum $-U_N$. Multiply by $3^{J_0+1}$. This gives integers with sum of positive entries $2^Nv$, and the last positive entry is prime to 3 by the unique final one. The gcd is at most 7 by the first entry. The radical divides $\operatorname{rad}(42v\prod C_i)$. Dehomogenizing the nonzero homogeneous exceptional polynomial of SharpHigherABC at 7 and changing to partial sums gives a nonzero polynomial as in (1). Take $D$ at least its degree. The rational specialization proves the claim with a fixed constant after absorbing the gcd. For a constant polynomial no exclusion is required.

At a hypothetical first failure, $N=3k+1$ with $k$ marked positions. The number of possibly exceptional choices of $m$ cuts is $O_{g,\epsilon}(k^{m-1})$ out of $\binom{k-1}{m}$. More strongly, among the first $L$ positive marked positions, the same bound $O_{g,\epsilon}(L^{m-1})$ applies to cuts that could be exceptional **at even one later endpoint**, including endpoints arbitrarily far beyond that sample. Each fixed hyperplane fixes at most one position once the other $m-1$ are given. The first marked position at time 0 is omitted.

## 5. A consequence for every first failure, including resonant cuts

There is also a way to dispense with all restrictions on the cuts at the price of checking neighboring partitions. Given fixed $g$ and $\epsilon$, there exists a fixed integer $R$ such that if every cut can be varied independently over $R$ consecutive marked positions in disjoint ordered lists, one can choose the cuts once and obtain the boxed estimate for **all** endpoints beyond the lists. This follows by counting the hyperplanes' intersections with the grid, each of size at most $R^{m-1}$. For a fixed endpoint the polynomial grid argument in [the pair proof](pair_escape.md) may give a smaller required list size.

Equivalently, for every fixed $g$ and $\delta>0$ one can choose $R$ so that at every sufficiently large first failure one cannot have
$$
 \log_2\operatorname{rad}\Big(\prod C_i\Big)\le(1-\delta)N
$$
for all cuts in such a grid. Indeed use $v\le 8(3/2)^N$ and choose $\epsilon$ small compared with $\delta$. The same exclusion holds at surviving horizons. The theorem does not bound $R$ uniformly in $g$, and irregular words with one-third marked positions need not exhibit such a low-radical grid at fixed $g$.

The [finite checks](check_internal_cuts.py) verify identities and test grids. They do not certify the asymptotic theorem.

## 6. A finite test using both ends of a run of zeros

This is independent of the real limit and of the Subspace Theorem. It makes one part of the exceptional set explicit, even with degree changing at each horizon. For a given polynomial let $R_p$ be the range of $v_p$ among its nonzero coefficients. The polynomial may be rescaled arbitrarily. Set
$$
 G_i=s_i-1-\max\{j<s_i:w_j=1\},\quad G=\max_i G_i,\qquad
 L=J_0+1,\quad T=\min\{j\ge N:w_j=1\},\quad F=T-L.
$$
Thus $F$ is the length of the full run of zeros straddling the end of the word, with $F=0$ possible at a general endpoint. At a first failure $F\ge3$ since a final one adds two units to a nonnegative balance. For these definitions the first digit is 1. Write $A=R_2+R_3+DG$. Then
$$
 \boxed{
  A<F,\qquad D^2 F+D A <\Delta_{D^2}(s)
  \quad\Longrightarrow\quad
  P(U_{s_1},\ldots,U_{s_m},U_N)\ne0.} \tag{2}
$$
More precisely if $\Delta_{D^2}(s)>D A$, every zero has either $F\le A$ or $F\ge(\Delta_{D^2}(s)-D A)/D^2$. These are concrete tests for an available polynomial. SharpHigherABC alone does not give the $D,R_p$ needed for a numerical orbit cutoff.

**Proof.** The 2-adic orders of the variables are $(s,T)$. Their 3-adic orders are $-(s-G_{\bullet},L)$ by the unique final summand in the formula for $U_t$, where $G_{\bullet}$ denotes the vector of preceding zero counts. If the polynomial vanishes, at each prime two different monomials must tie at minimum valuation including their coefficients. Neither tie can have equal endpoint exponents under $\Delta_{D^2}(s)>DA$. Such a tie would give a nonzero internal relation of positive and negative weights at most $D$ and value at most $R_2$ or $R_3+DG$. Orient the ties to give endpoint exponent differences $1\le q,r\le D$. Their internal exponent differences $u,v$ satisfy
$$
 |u\cdot s+qT|\le R_2,\qquad
 |v\cdot s+rL|\le R_3+DG .
$$
Here $u^+$ has weight at most $D-q$ and $u^-$ at most $D$. The corresponding bounds for $v$ use $r$. The dot product with $G_{\bullet}$ is bounded by $DG$ since its entries are nonnegative. Subtract after cross-multiplication:
$$
 |(ru-qv)\cdot s+qr F|\le rR_2+q(R_3+DG).
$$
If $ru=qv$, division gives $F\le A$. Otherwise both signs of $ru-qv$ have weight at most $D(r+q)-rq\le D^2$ and so $\Delta_{D^2}(s)\le D^2 F+D A$, as claimed.

On the actual orbit take $s=(128,648)$ and $D=2$. Here $G=0$ and $\Delta_4=128$. If all coefficients are units at both 2 and 3, (2) applies whenever $1\le F\le31$. The [script](check_internal_cuts.py) independently checks both valuation minima for all 1,023 nonempty monomial supports on each of 86 later runs with $3\le F\le31$ ending by step 2,000. These are genuine parity runs, without a first-failure requirement. The finite test can allow a polynomial of arbitrarily large ordinary coefficient height if its coefficient valuations have small ranges.
