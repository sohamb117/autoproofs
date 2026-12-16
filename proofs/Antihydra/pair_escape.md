# Removing the exceptional curve at every split of the actual orbit

Research derivation for independent review. Section 1 uses only the classical [p-adic Subspace Theorem, Schlickewei, Theorem 1.1 in Evertse's notes](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1). Section 2 assumes the rational specialization of [SharpHigherABC, lines 378–392 of the MIT report](https://math.mit.edu/~drew/abc/index.html). I have not independently audited that theorem. No assumption on the algebraicity of the real orbit constant is required for the two-variable result. Section 3 explains a limitation in higher dimensions.

## 1. A pair of orbit values escapes every fixed curve

Put $a=2/3$, $b=\log_2 3$, $\alpha=b-1$, $d_0=7$, $w_i=d_i\bmod 2$, $2d_{i+1}=3d_i+w_i$, and
$$
 U_i=a^i d_i=7+\tfrac13\sum_{s<i}w_s a^s,\qquad K=\lim_i U_i .
$$
There are infinitely many ones, since a zero tail would require an integer $d_i>0$ divisible by every power of two. We have
$$
 7\le U_i<K\le8,\quad v_2(U_i)\ge i,\quad
 |U_i|_3\le3^i,\quad K-U_i\le a^i.
$$
When $w_i=1$, $v_2(U_i)=i$ and $K-U_i\ge a^i/3$. All denominators are powers of three.

**Theorem.** For each nonzero $P\in\mathbb Q[X,Y]$, there is a threshold $M(P)$ such that
$$
 M(P)\le i<j,\quad U_i<U_j \quad\Longrightarrow\quad P(U_i,U_j)\ne0 .
$$
This also holds with any other fixed positive integer start. The threshold may depend on the start. For clarity it is essential to exclude equal values, which occur on a run of zeros.

**Proof.** Suppose infinitely many counterexamples exist with $i\to\infty$. Advance each index to the next one at or after it, which leaves both values unchanged and the indices strictly ordered. Divide out all powers of $X-Y$ in $P$. Passing to the limit gives a nonzero univariate polynomial vanishing at $K$. Thus $K$ is algebraic under the counterexample hypothesis.

Pass to a subsequence with $i/j\to r\in[0,1]$. Choose a nonzero rational polynomial relation $F$ of least total degree $D$ holding on infinitely many of these pairs, and restrict to that infinite subsequence. Take the space of polynomials of degree at most $D$ modulo all relations holding throughout this subsequence. Its relation space is exactly the line spanned by $F$ after discarding finitely many points if we have chosen an irreducible curve containing infinitely many points. Indeed choose an irreducible factor over $\mathbb Q$ vanishing infinitely often, necessarily of degree $D$. Two relatively prime plane polynomials have finitely many common points by elimination. The same argument shows every nonzero class over $\mathbb Q$ vanishes only finitely often. Relations with algebraic coefficients on the rational pairs are obtained by extending scalars, by rational linear algebra.

Give $X^pY^q$ weight $pr+q$. Write $W$ for the sum of weights of all monomials of degree at most $D$, and $l,h$ for the minimum and maximum weights in $F$. Use a rational evaluation vector from a monomial basis of the quotient including 1. It has dimension at least two. At each place take a different basis as linear forms on this vector.

* At 2 omit a monomial of weight $l$ in $F$. The log base two of the product of absolute values is at most $-(W-l)j+o(j)$.
* At 3 omit a monomial of weight $h$ in $F$. The corresponding log is at most $b(W-h)j+o(j)$.
* At infinity use $(X-K)^p(Y-K)^q$. In these coordinates the relation is $F(X+K,Y+K)$, whose maximum weight is at most $h$ since weights are nonnegative. Omit any monomial with nonzero coefficient in that relation, of weight $c\le h$. The log is at most $-\alpha(W-c)j+o(j)$.

Each list is independent by the omitted nonzero coefficient. The total log is bounded above by
$$
 (l-bh+\alpha c)j+o(j)\le -(h-l)j+o(j).
$$
Clearing the evaluation vector to primitive integers does not change the three-place product since it contains 1 and only powers of 3 occur as denominators. Its sup norm is at most $8^D3^{Dj}$. If $h>l$, Schlickewei's theorem therefore puts all sufficiently late vectors in finitely many proper rational linear subspaces. This contradicts the finite-zero property of a nonzero class.

It remains that all monomials in $F$ have the same weight. If $r=0$, factor out the common power of $Y$ to get a univariate relation on infinitely many distinct $U_i$. For irrational $r$ there is only one monomial, impossible. Otherwise put $r=p/q$ in lowest terms, $0<p\le q$. Dividing by one monomial gives a nonzero Laurent polynomial in $X^q/Y^p$. Along a further subsequence $U_i^q/U_j^p$ must therefore be constant, equal by convergence to $K^{q-p}$. If $p=q$ this contradicts strict inequality. If $p<q$, then
$$
 q\ln(K/U_i)=p\ln(K/U_j)
$$
is also impossible since $K>U_j>U_i>0$. This proves the theorem. In fact this last argument uses only strict ordering.

## 2. A uniform four-term radical estimate without exceptional cuts

Let $0=i_1<i_2<\cdots<i_k=J$ be the one positions before $N$. Assume $k\ge2$. Split at any $s=i_{l+1}$ with $1\le l<k$. Set
$$
 A=\sum_{t<s}w_t2^t3^{s-1-t},\qquad
 B=\sum_{s\le t\le J}w_t2^{t-s}3^{J-t}.
$$
With $v=d_N/3^{N-1-J}$, an integer because the final steps are even, the positive identity is
$$
 7\cdot3^{J+1}+3^{J+1-s}A+2^sB=2^Nv=H.
$$
The radical of the four terms is $\operatorname{rad}(42ABv)$. The common gcd is at most 7 since the last positive entry is prime to 3.

**Conditional consequence.** For every $\epsilon>0$, a single $C_\epsilon$ works for all $N$ and all such splits:
$$
 \boxed{2^N v\le C_\epsilon\,\operatorname{rad}(42ABv)^{1+\epsilon}.}
$$
In particular, uniformly in the split,
$$
 \log_2\operatorname{rad}(AB)\ge N-o(N).
$$
This includes a split chosen to minimize the radical after observing the entire word. The bound counts each common prime once.

Indeed the three positive entries divided by $3^{J+1}$ are exactly
$$
 (7,\ U_s-7,\ U_N-U_s).
$$
A nonzero homogeneous exceptional polynomial in these three entries gives a nonzero polynomial in $(U_s,U_N)$ by dehomogenizing at 7 and making an invertible affine change. Here $U_N>U_s$ since $w_s=1$. Section 1 excludes its zeros for every sufficiently late $s$. Apply sharp higher abc over the rationals with three positive coordinates, absorbing the common gcd into the constant.

For the finitely many earlier $s$, combine the first two positive terms to get $3^{J+1-s}(7\cdot3^s+A)$. Its non-3 factor is fixed at each $s$ and bounds the common gcd since $3\nmid B$. Ordinary abc on the resulting triple proves the estimate with a constant depending on $s$, and taking a maximum suffices. Finally use $v\le8(3/2)^N$ and $\operatorname{rad}(42ABv)\le42v\operatorname{rad}(AB)$, and let $\epsilon$ tend to zero.

A more discriminating statement keeps the terminal prime factors. Write $R=\operatorname{rad}(42v)$ and $P$ for the product of distinct primes dividing $AB$ that do not divide $42v$. Then
$$
 \log_2 P\ge N+\log_2(v/R)-o(N).
$$
Thus if the endpoint contains large repeated prime powers the two blocks must supply additional primes. Equivalently, the total logarithmic loss from repeated factors in $42ABv$ is at most $b(J+1)-N+o(N)$, using $AB<3^{J+1}$.

**Why this differs from the three-run calculation.** The two groups may each contain arbitrarily many runs. There is no requirement of periodicity or low switch count. The argument also applies to all other fixed odd starts on replacing 7 by that start, with start-dependent constants. It provides no uniform estimate over the user's varying odd multipliers.

## 3. More cuts

The proof has an extension when $K$ is algebraic. For any fixed number of indices $i_1<\cdots<i_m$ with $i_m\to\infty$ and $i_h/i_m\to r_h$ **distinct and positive**, no fixed nonzero polynomial can vanish infinitely often on $(U_{i_1},\ldots,U_{i_m})$. Here one uses the original indices without advancing.

To verify this, pass to a subsequence on which every rational polynomial either vanishes always after finitely many terms or is nonzero eventually, by diagonal selection. In each degree use the quotient by the eventual relations. Bases over the rationals have the same independence over algebraic numbers for evaluations on a sufficiently late tail. Assign weights $r_h$ to variables. Among monomial bases take sums of weights $W_{\min},W_{\max}$ at 3 and 2 respectively. A minimum-weight basis can be chosen greedily in increasing weight, starting with 1. The translated monomials with those same indices are still a basis, since translation adds only terms of strictly smaller weight spanned by earlier choices. At infinity take a translated basis of maximum summed weight $W'_{\max}\ge W_{\min}$. The same product argument gives
$$
 W_{\max}-W_{\min}+\alpha(W'_{\max}-W_{\min})\le0.
$$
Here a one-dimensional quotient cannot occur in positive degree, since all coordinates tend to $K$ without reaching it, and each has infinitely many distinct values.

Both differences vanish. Every omitted monomial must therefore expand only into basis monomials of its own weight, since exchange with any nonzero coefficient gives another basis. The same is true after translation. The ideal of eventual relations over the algebraic numbers is invariant under both Euler derivations
$$
 \sum r_h X_h\partial_h,\qquad \sum r_h(X_h-K)\partial_h
$$
after extension to real coefficients (weight components of each relation already belong to the ideal). Subtract and commute repeatedly with the first derivation. Since $K\ne0$, the ideal is invariant under $\sum r_h^j\partial_h$ for $1\le j\le m$. The Vandermonde matrix is invertible, so all partial derivatives preserve the ideal, impossible for a nonzero proper ideal in characteristic zero.

For transcendental $K$, any persistent relation has to vanish identically on the whole diagonal. In two variables this forces a removable factor. In three or more variables it need not. Independently of $K$, rationally independent $r_h$ exclude any fixed relation by the unique least 2-adic weight if the chosen indices are one positions.

## 4. Many groups with an arbitrary prescribed split

Here is an unconditional way to handle the diagonal issue in the polynomial test. The resulting height inequality again assumes SharpHigherABC. Fix $g\ge2$ digit groups and include the seed separately. Fix $\epsilon>0$ and let $D$ be the exceptional degree for $g+1$ positive coordinates. Choose any one of the $g-1$ interior cuts and prescribe its position $s$ at a one, with $s$ sufficiently late. At each remaining cut allow **any** list of $D+1$ distinct one positions, with the lists and prescribed cut strictly ordered, after the first one and before $N$.

One combination of these cuts satisfies
$$
 2^Nv\le C_{g,\epsilon}\operatorname{rad}\left(42v\prod_{\nu=1}^g C_\nu\right)^{1+\epsilon},
$$
where $C_\nu$ is the digit sum $A$ or $B$ of section 2 on that group with its index reset to zero. Powers of three from trailing zeros can be removed. In fact, for independent uniform choices from larger ordered lists of size at least $M$, the fraction failing the polynomial test is at most $D/M$.

To see this, divide by $3^{J+1}$ as before and express the positive coordinates as the seed and successive differences of $7,U_{s_1},\ldots,U_{s_{g-1}},U_N$. The resulting polynomial is nonzero by the triangular affine change of variables. Regard it as a polynomial in the free cuts. At least one coefficient is a nonzero rational polynomial of the prescribed $U_s$ and $U_N$. Section 1 ensures its nonvanishing for every sufficiently late prescribed split, uniformly over $N>s$. There are finitely many possible slots for that split. The free lists consist of distinct normalized values by strict increase between one positions. The elementary polynomial grid bound now gives $D/M$ (induct on variables, applying the univariate root bound to the leading coefficient and then the last variable). The same gcd bound as in section 2 applies.

Thus for fixed dimension, even lists selected after the digits are known and concentrated near specified target cuts work. The cost in the number of one positions is explicit in $D$, while their distance in ordinary time may be large. A dimension growing with $N$ would also need uniform control on the threshold in section 1 for the resulting coefficient polynomials.

## Scope

The uniform inequality is a fixed-dimension conclusion. It supplies no rate as the number of groups increases. An irregular word with $(N-1)/3$ ones can give two coefficients whose combined bit length is nearly $N\log_2 3$. The proved lower bound of $N-o(N)$ bits on their radical is compatible with that size. A first failure of seven remains possible under these estimates. The [integer checks](check_pair_escape.py) test the algebra and selected finite instances only.
