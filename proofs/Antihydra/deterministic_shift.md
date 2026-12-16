# One explicit multiplier and a quadratic prime test for the whole prefix

For the first $N$ input parities from 7, a single explicit parity-preserving multiplier suffices to give independence of all the active quadratic signs as rational square classes. This part is elementary, including the multiplier choice. In particular no exceptional set from higher abc needs to be controlled. The [earlier shift approach](global_shift.md) used moving binary forms to obtain a majority of good shifts with much smaller bit lengths.

For a finite prime version I assume [the reported extended RH for number fields, lines 224–245](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L224-L245) and use [Grenié and Molteni, Corollary 1.2](https://sites.unimi.it/molteni/research/papers-pdf/33-molteni-Explicit_versions_of_the_prime_ideal_theorem_for_Dedekind_zeta_functions_under_GRH.pdf#page=3). I have not independently checked the formal proof of ERH. Only the rationals and real quadratic fields are needed. No assertion of non-halting follows without an additional prime estimate.

## The test

Fix $N\ge1000$, $L=N+10$, $B=6L^2$. Use
$$
 a=1+2^B,\qquad D_0=7a,\qquad D_{i+1}=\lceil3D_i/2\rceil,\qquad X_i=D_i+1 .
$$
Let $A_i=6D_iD_{i+1}$ and $B_i=6X_iX_{i+1}$ for $0\le i<N$. Here $B_i$ denotes the second list, while $B$ alone is the exponent. If $d_i$ denotes the unshifted orbit from 7, then
$$
 D_i=d_i+7\cdot2^{B-i}3^i\qquad(0\le i\le N).
$$
The integer differences are even through input $N-1$, which proves the identity inductively. Thus $E_n$, the number of odd inputs from 7 before time $n$, is unchanged simultaneously for $n\le N$.

Draw independently with replacement
$$
 k=\left\lceil\frac{N/3+6}{\log_2 L}\right\rceil
$$
primes $p_j$ in $(L^{12},2L^{12}]$ with probabilities proportional to $\ln p$, excluding divisors of $6\prod_{i=0}^N D_i X_i$. Write $P_N(n)$ for the probability that
$$
 \prod_{j=1}^k (A_i/p_j)=+1\quad\text{for every }0\le i<n
$$
where the symbols are Legendre symbols. Under the stated ERH hypothesis,
$$
 \boxed{\left|2^{n/3}P_N(n)-
 \frac{(4/3)^{n-E_n}(2/3)^{E_n}}{(32/27)^{n/3}}\right|\le1/64
 \quad(1\le n\le N).} \tag{1}
$$
In particular survival through $N$ is equivalent to
$$
 \max_{1\le n\le N}2^{n/3}P_N(n)<9/8.
$$
Indeed the exact tilt ratio is $2^{n/3-E_n}$. Survival gives at most $1+1/64$ on the prime side, while even one failed prefix gives at least $2^{1/3}-1/64>9/8$. Using only $n=N$ for each $N\equiv1\pmod3$ also suffices after checking small horizons. The probability is a mathematical test, with no claim of efficient evaluation by rare-event sampling.

## An elementary nonsquare lemma

Let $a_1,\ldots,a_{2m}$ be distinct positive integers at most $A$, $m\ge1$. Set $C=4mA$. If the integer $Z$ satisfies
$$
 Z>4\cdot16^m(m+2) C^{2m},
$$
then $F(Z)=\prod_j(Z+a_j)$ is not a square.

Take the formal expansion
$$
 \prod_j(1+a_j t)^{1/2}=\sum_{i\ge0}c_i t^i,\qquad
 G(Z)=\sum_{i=0}^m c_i Z^{m-i}.
$$
Then $4^ic_i$ is integral since $4^j\binom{1/2}{j}$ is integral (for $j\ge1$ it is $2(-1)^{j-1}$ times the $(j-1)$st Catalan number). Also $|c_i|\le\binom{2m+i-1}i A^i\le C^i$ for $i\le m$ by expanding the product. Hence $G(Z)>Z^m/2$. The polynomial $R=F-G^2$ has degree at most $m-1$ by coefficient matching, and is nonzero because $F$ has only simple roots. Its coefficients are bounded by $(m+2) C^{2m}$ in absolute value by the binomial bound for $F$ and convolution for $G^2$. The polynomial $16^mR$ is integral. Its leading nonzero term at $Z$ dominates all lower terms since $Z-1$ exceeds the coefficient bound for $16^mR$. Thus $R(Z)\ne0$. Yet
$$
 |\sqrt{F(Z)}-G(Z)|\le |R(Z)|/Z^m
 \le 2(m+2)C^{2m}/Z<4^{-m}.
$$
This is impossible for an integral square root since $4^mG(Z)$ is integral.

## A single shift works for every edge selection

Normalize the two paths at time $i$ by multiplying by $(2/3)^i$. The unshifted intervals $(2/3)^i[d_i,d_i+1]$ are nested. One endpoint moves strictly into the interior at every step while the other stays fixed. All newly introduced endpoints are distinct, including from the two original endpoints. In the shifted orbit all these values are translated by the same $7\cdot2^B$.

Multiply the normalized values by $3^N$. The distinct vertices are now integers $Z+a_j$ with $Z=7\cdot 2^B3^N$ and $0<a_j\le8\cdot3^N$. Any selection of $2m\le N+2$ vertices meets the lemma's size condition. For example $\log_2 C<4L$ and $2+4m+\log_2(m+2)+8mL<6L^2$. The proof in fact permits every integer multiplier $1+2^B u$ with $u\ge1$.

For each path, the product of its successive scaled vertices divided by $A_i$ or $B_i$, respectively, equals
$$
 \frac{3^{2N}(2/3)^{2i+1}}{6}
 =\left(3^{N-1}(2/3)^i\right)^2.
$$
Thus a stationary edge gives a square. The moving edges form two disjoint paths upon deleting stationary loops. Any nonempty selection of moving edges has a nonempty even set of odd-degree vertices. The selected product agrees modulo rational squares with the product of these vertices, which the lemma proves nonsquare. Consequently the full joint list has squareclass rank $N$, and the two separate ranks on each prefix are exactly $E_n,n-E_n$. At odd $D_i$ it is the left path that moves.

## Prime bound with explicit slack

Let $Y=L^{12}$, $W$ the allowed prime weight, $M$ any nonempty product of distinct moving entries. Then $M$ is positive nonsquare. Each path value is below $2^{7L^2}$ by the translation formula, so $\ln(4M)$ and $\ln(6\prod D_iX_i)$ are each at most $20L^3$. The discriminant of $\mathbb Q(\sqrt M)$ is at most $4M$. For either that field or the rationals, at $y=Y,2Y$ the cited estimate gives
$$
 |\psi_K(y)-y|\le \sqrt y\left[
 (\ln y/(2\pi)+2)\ln |\Delta_K|+
 [K:\mathbb Q]((\ln y)^2/(8\pi)+2)
 \right].
$$
This is at most $200\sqrt Y L^3\ln L$ using $\ln y\le13\ln L$. For both fields the contribution of rational prime powers $p^a\le y$, $a\ge2$, to the ideal sum is at most $2\sqrt y\ln y$ by summing over $p\le\sqrt y$. Outside the excluded primes the difference of the degree-one counts is $(M/p)$ by splitting in the quadratic field. Removing the excluded primes costs at most $40L^3$ in each field. Consequently $W>Y/2$ and
$$
 \left|\mathbb E_p(M/p)\right|\le10^4(\ln L)/L^3<1/L.
$$
For $k$ independent draws the expectation of the product is at most $L^{-k}$ in absolute value. Expand the all-positive indicator as the product of $(1+\text{sign})/2$ over the $E_n$ moving left edges. Only the empty subset gives a constant contribution, $2^{-E_n}$. The absolute error is bounded by $L^{-k}\le 2^{-N/3-6}$ since the expansion coefficients sum to one. This proves (1).

## What remains

This replaces the earlier median over shifts with one prescribed multiplier and uses primes of polynomial size through a product of independent signs. It proves that the prime statistic resolves a one-step deficit if its value can be controlled. The remaining estimate is an upper-tail question for the time of the first negative product sign, or equivalently an upper bound for the probability of no such sign through each prefix. The per-character upper bounds above alone do not give that inequality.

## Checks

[The verifier](check_deterministic_shift.py) checked all 511 nonempty even subsets of the ten translated vertices for $N=8$ by integer square roots. It separately checked survival through 1000 by direct iteration. For the following horizons it used the first $N+32$ admissible primes above one million, reduced the prescribed shift modulo each prime, and checked all prefix ranks with binary elimination.

| Horizon | Last prime | Joint rank | Left rank | Right rank |
|---:|---:|---:|---:|---:|
| 32 | 1000849 | 32 | 17 | 15 |
| 128 | 1002101 | 128 | 63 | 65 |
| 512 | 1007309 | 512 | 257 | 255 |
| 1024 | 1014263 | 1024 | 514 | 510 |

These are finite rank tests on separate prime lists. They do not evaluate the weighted probability in (1) or verify ERH.
