# A finite field test via Dedekind GRH and the exact geometric progression

Research reduction, assuming the [Dedekind zeta critical-line assertion for all number fields reported by OpenAI](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L223-L245). I have not independently verified that result. The following use of it involves fields of degree growing linearly with the horizon. No Artin holomorphy assumption or bound on a splitting-field discriminant is required.

## Two tests

Let $N\ge10^6$, $X=N^8$, and consider only primes $X<p\le2X$. For a list of polynomials $\mathcal L$ put
$$
 U(\mathcal L)=\frac{2}{X}\sum_p(\ln p)\#\{r\in\mathbb F_p^*: (r/p)=-1,\quad
 \operatorname{ord}_p(r)>N^3,\quad F(r)=0\text{ for some }F\in\mathcal L\}.
$$
A multiplier is counted once per prime, no matter how many prefixes hit. Here $(r/p)$ is the Legendre symbol. Take $d_0=7$, $w_i=d_i\bmod2$, $2d_{i+1}=3d_i+w_i$, $x_i=d_i+1$, $E_N=\sum_{i<N} w_i$.

**Exact version.** For $0\le j<N$ let
$$
 F_j(z)=z^{N+1}+(N+24)z^N+21+\sum_{i=0}^j w_i z^i.
$$
Then
$$
 |U(\{F_j\})-E_N|<1/100. \tag{1}
$$
In particular for $N=3k+1$, survival at that horizon is equivalent to $U>k+1/2$. The finite lower bound on this union for all such $N$ is open. A simple upper bound on individual prime sums is insufficient.

**One-sided version with no added terms.** For $12\le j<N$ put
$$
 B_j(z)=2042-\sum_{i=12}^j(1-w_i)z^{i-11}.
$$
Then
$$
 N-E_N\le4+U(\{B_j\})+1/100. \tag{2}
$$
A sufficient condition for survival at $N=3k+1$ is $U(\{B_j\})<2k-3.5$. The simpler moving target here is a fixed 2042. The possible contribution from extra factors prevents reversing this test. Both estimates allow the first million steps to be handled by [direct iteration](check.py).

The point of (2) is that it requires no polynomial factor selection in its statistic. The bound one would need on this prime average does not follow from GRH here. Both statistics still require access to the digits or their generating polynomials. This is a reformulation and is computationally much more expensive than counting the digits directly.

## Exact exponent constraint and the distinguished roots

Write $a=2/3$ in the 2-adic integers. Telescoping gives
$$
 F_j(a)\equiv 3d_{j+1}a^{j+1}\pmod {2^N}.
$$
Thus the bit at $j+1<N$ can be recovered by dividing by $2^{j+1}$ and reducing modulo 2. The two added terms preserve all these congruences. Every $F_j$ is monic of constant 22. On the unit circle $(N+24)z^N$ strictly dominates the sum of the other terms, bounded by $1+21+N$. By Rouché there is just one root outside, counted with multiplicity, and none on the circle. A nontrivial monic integral factorization would leave a factor all of whose roots lie strictly inside, with nonzero integer constant of magnitude below one. Thus $F_j$ is irreducible. There are precisely $E_N$ different polynomials since $w_0=1$. For a root $\alpha$ its rational norm has absolute value 22, so $\alpha$ cannot be a square in $\mathbb Q(\alpha)$.

For the second test use $x_{11}=681$, $x_{12}=1021$. The inputs through index 11 contain four odd terms. The recurrence $2x_{i+1}=3x_i-(1-w_i)$ gives
$$
 B_j(a)=3x_{j+1}a^{j-10}.
$$
Each $B_j$ has constant 2042 and linear coefficient $-1$. Hensel's lemma gives a unique root $\alpha_j$ in $2\mathbb Z_2$, with $v_2(\alpha_j)=1$. Indeed $v_2(B_j(a))=v_2(a-\alpha_j)$ since the remaining divided difference is odd. Distinct prefixes with a new odd input have different such roots. A difference polynomial has a unique lowest power with coefficient $\pm1$, so cannot vanish at any nonzero element of positive 2-adic valuation. Each new root therefore has a distinct monic minimal polynomial $G_j$ dividing $-B_j$, since identical minimal polynomials would force a common root. In particular it cannot be a square in its field, which embeds in $\mathbb Q_2$ via this root.

This also gives an unconditional degree restriction. For $s=\deg G_j$, $G_j(a)$ is divisible 2-adically by $2^{j-10}$ since the complementary factor is odd at $a$ (the linear coefficient is odd). Moreover $3^sG_j(a)$ is a nonzero integer. Writing $\mathcal M$ for Mahler measure, each factor $|2-3\alpha|$ is at most $5\max(1,|\alpha|)$, so
$$
 2^{j-10}\le 5^s\mathcal M(G_j)\le5^s(2042+N).
$$
In fact $5$ can be replaced by $3$ at a subexponential cost, as shown below.

## Uniform prime estimate

Consider either the distinct $F_j$ or the distinguished $G_j$, naming the chosen polynomials $P$. There are at most $N$ of them. For each use $P(z)$ and $P(z^2)$. The latter is irreducible by the nonsquare property and the tower law. The degrees are at most $3N$. The Mahler measures are at most $2N$ by multiplicativity, invariance under $z\mapsto z^2$ and the coefficient one-norm of the original polynomials. All logs in this section are natural. Put $L=\ln N$.

For either polynomial $Q$, with degree $D$, its absolute discriminant is at most $D^D\mathcal M(Q)^{2D-2}$ by the Vandermonde determinant and Hadamard. Hence the polynomial and field log discriminants are below $20NL$. For $Y=X,2X$, [Grenié–Molteni, Corollary 1.2](https://sites.unimi.it/molteni/research/papers-pdf/33-molteni-Explicit_versions_of_the_prime_ideal_theorem_for_Dedekind_zeta_functions_under_GRH.pdf#page=2) gives
$$
 |\psi_K(Y)-Y|\le\sqrt Y\left[(\ln Y/(2\pi)+2)\ln\Delta_K+
 ((\ln Y)^2/(8\pi)+2)D\right]<100\sqrt Y\,NL^2 .
$$
Here $K$ is generated by a root of $Q$. All contributions from prime ideal powers with norm $p^a$, $a\ge2$, are bounded by $D\sqrt Y\ln Y$ since $p\le\sqrt Y$ and the sum of residue degrees over $p$ is at most $D$. At other primes the degree-one count equals the number of distinct roots modulo $p$ off the polynomial discriminant by Dedekind factorization. The discrepancy over bad primes is at most $D\ln|\operatorname{disc} Q|$. Subtract at the two endpoints. Thus the weighted root count on the prime interval differs from $X$ by at most $500\sqrt X NL^2$ per polynomial.

At these primes no root is zero because the constant divides 2042 or equals 22. Subtract half the count for $P(z^2)$ from that for $P(z)$ to count nonsquare roots exactly. Each $P$ contributes $X/2$ up to $750\sqrt X NL^2$.

**Removing overlaps.** For monic integral coprime $P,Q$ the number of common distinct roots modulo $p$ is at most $v_p(\operatorname{Res}(P,Q))$. Indeed multiplication by $Q$ on $\mathbb Z[z]/P$ has determinant the resultant and its reduction has nullity at least that common root count. For distinct chosen $P,Q$ the log resultant is at most $20NL$: one may use the root product bound $2^{\deg P\deg Q}\mathcal M(P)^{\deg Q}\mathcal M(Q)^{\deg P}$ for general polynomials, but that gives a quadratic term. Instead use that $P,Q$ divide distinct originals. In the second test the originals could in principle have common factors. Use the following uniform argument in both cases. Evaluate the original polynomial containing $Q$ on the roots of $P$. It is coprime to $P$ by the distinct-root argument above. Its coefficient one-norm is at most $2N$, so its resultant with $P$ has absolute value at most $(2N)^{\deg P}\mathcal M(P)^{N+1}$. This bounds the desired log resultant.

**Removing low orders.** None of the chosen polynomials is cyclotomic by the nonsquare norm of absolute value 22 or the positive 2-adic valuation, respectively. For each integer $1\le m\le N^3$, common roots with $z^m-1$ thus cost at most $\deg P\ln2+m\ln(2N)$ in weighted count by the same argument. Summed over $m$ this is below $4N^6 L$ per polynomial.

The total normalized error for the chosen union is bounded by
$$
 1500L^2/N^2+40L/N^5+8L/N<.01
$$
throughout the stated range. For (1) this union is the full statistic. For (2) it is contained in the stated union and has $N-E_N-4$ polynomial contributions.

## A sharper degree bound without a prime hypothesis

Here is a useful elementary improvement in the preceding argument. For any monic separable integral polynomial $G$ of degree $s\ge1$ and $m\ge1$, put $D=s+m$. Append to the Vandermonde rows for its roots the $m$ divided-derivative evaluations of orders $0,\ldots,m-1$ at $a=2/3$, using columns of powers $0,\ldots,D-1$. The confluent determinant has magnitude
$$
 |\operatorname{disc}G|^{1/2}\,|G(a)|^m.
$$
This follows by replacing the last $m$ monomials with $G(z)(z-a)^j$, $0\le j<m$, a unit triangular column change. The divided derivatives of those polynomials give a triangular block of diagonal $G(a)$. Each evaluation row at a root $u$ has norm at most $\sqrt D\max(1,|u|)^{D-1}$ and the row of divided derivatives of order $j$ has norm at most its one-norm, at most $(1-a)^{-j-1}=3^{j+1}$. Hadamard and integrality of the nonzero discriminant give
$$
 \ln|G(a)|\le\frac{s\ln D}{2m}+\frac{D-1}m\ln\mathcal M(G)+\frac{m+1}2\ln 3.
$$
For $G_j$ use $m=\lceil\sqrt{(j+1)\ln(j+2043)}\rceil$ and $\mathcal M(G_j)\le2042+j$. It follows unconditionally that
$$
 \deg G_j\ge (j-10)\log_3 2-O(\sqrt{j\ln j}).
$$
In particular the distinguished factor eventually has more than half the total degree. This does not force the digit density. It prevents a long prefix from satisfying the geometric constraint via a bounded-degree 2-adic factor. If $x_{j+1}$ is divisible by $2^r$, the lower bound improves by $r\log_3 2$ using the exact valuation above.

[Arithmetic checks](check_hit.py) test the 2-adic identity and the nonsquare subtraction. The small prime experiments use the shorter order cutoff $N$, not $N^3$, and do not test the analytic GRH estimates.

[The factor check](check_hit_factors.py) uses python-flint. For the 73 new odd-input prefixes at indices 12 through 160 inclusive the distinguished factor was the whole monic polynomial in every case. This finite observation is not used in the proof.
