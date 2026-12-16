# Sharp higher abc on Antihydra runs

This draft develops the proposed four-term identity for $E^aO^bE^c$. Here $E,O$ refer to even and odd inputs of $H(x)=\lfloor3x/2\rfloor$, so $E$ scores $+2$. I use [the SharpHigherABC statement checked by Andrew Sutherland](https://math.mit.edu/~drew/abc/index.html) over $\mathbb Q$, with fixed auxiliary parameters. The argument does not require a classification of the minimal four-term exceptional locus. I have not independently audited the reported theorem.

## The three-run radical bound has no remaining exceptional points

More precisely, for every $\epsilon>0$ there is a constant $C_\epsilon$ such that **every** three-run block with positive lengths, starting at any integer $x\ge2$, satisfies
$$
 H_*\le C_\epsilon\operatorname{rad}(6uv)^{1+\epsilon}. \tag{1}
$$
The notation for $EOE$ is $x=2^a u$, $X=3^a u$, $Y=2^c v$, where $X$ is the first odd input and $Y$ the first input of the last run. Then
$$
 3^b X-3^b+2^b-2^b Y=0,\qquad H_*=3^b X.
$$
Indeed $3^b(X-1)=2^b(Y-1)$. For $OEO$ instead set $x-1=2^a u$, $X=3^a u$, $Y=2^c v$ using the shifted coordinate at both junctions. Now $3^b(X+1)=2^b(Y+1)$ and $H_*=2^bY$. Both cases are covered by $X+\sigma=(2/3)^b(Y+\sigma)$ for $\sigma=-1,+1$ respectively. In both cases $X\ge3$, and the four integers have gcd 1 because they include both $3^b$ and $2^b$ up to signs. Their radical is exactly $\operatorname{rad}(6uv)$.

**Off the exceptional locus.** Choose the first three projective coordinates to be $[X:\sigma:-\sigma z]$, $z=(2/3)^b$. The sharp higher abc theorem for four summands gives (1) except possibly on $P(X,z)=0$ for some fixed nonzero polynomial. Dehomogenizing cannot kill a nonzero homogeneous polynomial on this chart. The following argument works for *any* such polynomial.

**Components with constant $z$.** There are only finitely many corresponding $b$. For each, combine the middle terms. Apply ordinary abc to the difference between $3^bX$ and $2^bY$, of fixed nonzero magnitude $3^b-2^b$. The common gcd divides this fixed difference. After dividing by it, the radical is bounded by $\operatorname{rad}(6uv)(3^b-2^b)$. All fixed factors can be absorbed into $C_\epsilon$.

**Components with nonconstant $z$.** There are only finitely many relevant points on each. To see this, suppose $b$ tends to infinity. Work over a fixed number field splitting the components and points at infinity. Use the curve inside $\mathbb A^1\times\mathbb G_m$ with coordinates $X,z,z^{-1}$. The points are integral outside a fixed set of places containing 2 and 3. Passing to normalization preserves this after enlarging that set, by the monic equations of a finite set of integral generators, excluding the finitely many singular points. The smooth completion has at least two points at infinity because $z$ has a zero and a pole. By [Siegel's theorem on integral points, p. 171](https://math.berkeley.edu/~vojta/cime/cime.pdf#page=59), infinitely many such points require genus zero and exactly two points at infinity.

After a fixed field extension choose a parameter $t$ putting these two points at zero and infinity. Then $z=\lambda t^m$ with $m>0$ and $X=\sum_{j=l}^h c_j t^j$ is a Laurent polynomial with nonzero extreme coefficients (the identically zero case is irrelevant). At a place over 2 we have $|t|\to0$, so integrality of $X$ forces $l\ge0$ by dominance of the lowest power. At a place over 3 we have $|t|\to\infty$, so $h\le0$. Thus $X$ is constant. But $2^b\mid X+\sigma$ and $X+\sigma\ne0$, a contradiction. This handles every nonconstant component. The proof via Siegel does not compute a last exception.

## General identity and the quantitative target

Let $r\ge2$ be the number of runs, $n$ their total length, and $s_i$ the times of switches, $1\le i<r$. Write $c_i=0$ on an even run, $1$ on an odd run, numbering runs from 1. Put $x-c_1=2^{s_1}u$ and $H^{s_{r-1}}(x)-c_r=2^{n-s_{r-1}}v$. The terminal shifted value is $H^n(x)-c_r=3^{n-s_{r-1}}v$. Multiplying the telescoping identity by $3^{s_{r-1}}/2^{s_1}$ gives
$$
 \boxed{3^{s_{r-1}}u+\sum_{i=1}^{r-1}(c_i-c_{i+1})2^{s_i-s_1}3^{s_{r-1}-s_i}-2^{n-s_1}v=0.} \tag{2}
$$
It follows by multiplying each step in the coordinate $x-c_i$ by $3/2$ and adding the reference change $c_i-c_{i+1}$ at a switch. The internal terms include pure powers of 3 and 2, possibly 1. The gcd is 1 and the radical is at most $6uv$. No proper nonempty subsum vanishes. A subsum of internal terms has a unique lowest 2-adic valuation. A subsum containing just the first endpoint plus internal terms cannot vanish since, before normalization, the total magnitude of internal terms is bounded by $\sum_{i\ge1}(2/3)^i=2$, while $x-c_1\ge2$ and the finite sum is strictly below 2. Use complements for the other cases. This does not exclude nonlinear exceptional varieties.

For any $r$, if the height bound with exponent $1+\epsilon$ holds for this tuple, then
$$
 2^n\le 6^{1+\epsilon} C_{r,\epsilon}(x-c_1)^{1+\epsilon} v^\epsilon
$$
by using $H_*\ge 2^{n-s_1}v$ and $2^{s_1}u=x-c_1$. At seed 8 we have $v\le8(3/2)^n$. At a first failure $n=3k+1$ the number of even inputs equals $k$, and since the word starts even and ends odd we have $r\le2k$. Consequently a uniform bound **on these run tuples including exceptional cases** with
$$
 \log_2 C_{r,\epsilon}\le \lambda r+B,\qquad
 \tfrac23\lambda+\epsilon\log_2(3/2)<1 \tag{3}
$$
would force a finite cutoff. **Concrete obstruction.** For $\epsilon=1/100$, $\lambda=1.48$, $B=7000$ this would cover the range above one million, but this proposed uniform bound is already false on seed 8. At $n=100000$ the actual orbit has $r=50051$ runs and 50159 even inputs. The displayed inequality for $2^n$ requires $\log_2 C_{r,\epsilon}-1.48r>25332$, even using the crude upper bound on the radical. The low even count at first failure provides additional information that this particular switch bound loses.

## A more promising choice of dimension

Use $d=x-1$ and one internal term **per even input**, without compressing switches. If the even positions are $0=i_1<\cdots<i_k=R$, then
$$
 7\cdot3^{R+1}+\sum_{j=1}^k 2^{i_j}3^{R-i_j}=2^n v,
 \qquad v=(x_n-1)/3^{n-1-R}.
$$
The trailing odd run makes $v$ integral. This is primitive because the first internal term is odd and the last internal term is a pure power of 2. All terms on the left are positive, so no proper subsum vanishes. The radical is at most $42v$, and $v<8(3/2)^n$. Sharp higher abc would require a bound for $k+2$ terms.

A concrete sufficient estimate for these tuples at $\epsilon=.01$ is
$$
 \log_2\left(\frac{2^n v}{\operatorname{rad}(42v)^{1.01}}\right)\le 2.95k+10000. \tag{4}
$$
At first failure $k=(n-1)/3$. Taking logs, (4) forces
$$
 (1-.01\log_2(3/2)-2.95/3)n
 \le 10000+1.01\log_2 42+.03-2.95/3,
$$
which is impossible above one million. The rate 2.95 allows a typical word with $k/n$ near one half, unlike the example using 1.48 per switch. Bound (4) is open. In particular the nonvanishing subsum check alone is insufficient. It would be circular to assume (4) simply because the parity count is expected to be large.

For fixed $r$, the weaker **length** conclusion $n\le(1+\delta)\log_2 x+O_{r,\delta}(1)$ also follows without sharp higher abc. Apply the [orbit separation argument](distance.md) to $x,H(x)$ over $n-1$ positions. Their disagreements are the switches. Use the height condition $3(H(x)-x)\le2^{(1-\eta)(n-1)}$ for fixed $\eta>0$ in place of the exponent 0.8, and refine the grid so its total rounding loss is below $\eta/2$. The same interval theorem bounds the exceptional lengths for fixed dimension. This gives no radical bound or uniform estimate of the form (3).

## A limitation of a term-count-only generalization

Dropping the algebraic exceptions for *arbitrary* nondegenerate tuples and retaining a constant of at most exponential growth in the term count is impossible. For fixed $A>1$, expand $(A+1)^m$ in $m+1$ positive binomial terms and move the left side to the right. The tuple has gcd 1, no proper vanishing subsum, height $(A+1)^m$, and radical at most $A(A+1)\prod_{p\le m}p$. By the prime number theorem the log of the latter is at most $m+o(m)$ for each fixed $A$. Taking $A$ arbitrarily large defeats any fixed exponential rate. This obstruction does not have the special alternating run form (2).

[The arithmetic check](check_runs.py) verifies 34,818 run tuples, including 2,047 EOE and 2,071 OEO blocks, the first 400 positive-term identities for seed 8 and the switch-count obstruction at 100,000. These checks are independent of the exceptional-locus argument.

Follow-up notes give [a fixed-run obstruction at first failure](exception.md) and [a proposed corrected bound](corrected.md).

The [grouping and interpolation argument](dictionary.md) quantifies a tradeoff between the height constant and the degree of the exceptional polynomial.
