# Linear independence bounds for overlapping parity blocks

Set $y_i=a_i-1$, $u_i=y_i\bmod 2$. Thus $u_i=1$ counts an even
height, $y_0=7$, $2y_{i+1}=3y_i+u_i$. Continue arithmetically
regardless of credit. Write $\beta=3/2$, $\alpha=\log_2\beta$.

For integers $m\ge1,d\ge0$ use the matrix
$$
 A_{ij}=u_{i+j}\qquad(0\le i<m,\quad 0\le j\le d).
$$
For integer $H\ge1$ satisfying
$$
 2^m>24H\beta^d,\qquad 7\beta^m>2^d(d+1)H, \tag{1}
$$
the map $c\mapsto Ac$ is injective on $\{0,\ldots,H\}^{d+1}$.

## Proof

Suppose a nonzero integer polynomial $Q$ of degree at most $d$
and coefficient magnitude at most $H$ satisfies
$(Q(E)u)_i=0$ for $0\le i<m$, where $E$ denotes forward shift.
Take such a polynomial of least degree. Write $v_i=(Q(E)y)_i$.
Then $2v_{i+1}=3v_i$ throughout these $m$ steps. Hence
$2^m\mid v_0$. By summing the recurrence,
$$
 y_i=\lambda\beta^i-r_i,\qquad
 \lambda=7+\tfrac13\sum_{j\ge0}u_j\beta^{-j},
 \qquad r_i=\tfrac13\sum_{j\ge0}u_{i+j}\beta^{-j}\in[0,1].
$$
Thus $7\le\lambda\le8$ and
$|v_0|\le 8H\sum_{j=0}^d\beta^j<24H\beta^d$.
By (1) $v_0=0$ and so $v_m=0$. In particular
$$
 7\beta^m|Q(\beta)|\le(d+1)H.
$$
If nonzero, $Q(\beta)$ has magnitude at least $2^{-d}$,
contradicting (1).

Factor $Q=(2X-3)R$. The quotient has integer coefficients.
Indeed the leading coefficient is even by evaluating at $3/2$
and clearing denominators, and subtraction of the corresponding
multiple of $2X-3$ preserves the root. Repeat until the remainder
is zero. Writing coefficients as $q_j=2r'_{j-1}-3r'_j$ with
$r'_{-1}=0$ gives $|r'_j|\le H$ by induction.

Now $w_i=(R(E)u)_i$ satisfies $2w_{i+1}=3w_i$ for the same
$m$ steps. Thus $2^m\mid w_0$, while $|w_0|\le dH<2^m$
since $24\beta^d>d$ by the binomial expansion. Hence
$w_0=\cdots=w_m=0$. This contradicts minimality of $Q$.
Applying the assertion to a difference proves injectivity.

## Consequences with effective parameters

Put $K=\sum_{i<m+d}u_i$. If $r$ is the rank over the rationals,
select $r$ spanning rows. Each corresponding coordinate on the box
has at most $1+H\min(K,d+1)$ distinct values. Thus
$$
 (H+1)^{d+1}\le (1+H\min(K,d+1))^r. \tag{2}
$$
For example, for $m=2d$, $d\ge100$, take $H=2^{\lfloor d/10\rfloor}$.
The first inequality of (1) follows from
$24<2^5$ and $\beta<2$. For the second,
$\beta^{2d}/(2^d H)\ge(9/8)^d2^{-d/10}$.
At $d=100$ the right side exceeds $101/7$ by integer comparison,
and its ratio per step is greater than $1.02$ as seen by taking
tenth powers. This exceeds $(d+2)/(d+1)$ throughout.
Hence
$$
 r\ge (d+1)\frac{\lfloor d/10\rfloor}
 {\lfloor d/10\rfloor+\log_2(d+2)}.
$$

More generally let $L(N)$ be the least order of a homogeneous
constant-coefficient linear recurrence over the rationals generating
the first $N$ digits, with coefficients allowed to depend on $N$.
Then
$$
 \liminf_{N\to\infty} L(N)/N\ \ge\ \alpha/(1+\alpha).
$$
Indeed take $d=\lfloor\theta N\rfloor$, $m=N-d$ for
$0<\theta<\alpha/(1+\alpha)$. Both $m-\alpha d$ and
$\alpha m-d$ grow at least linearly, so $H=2^{\lfloor\epsilon N\rfloor}$
works for all sufficiently large $N$ for any fixed positive
$\epsilon<\min(1-(1+\alpha)\theta,\alpha-(1+\alpha)\theta)$.
Equation (2) implies $r\ge d+1-O_\theta(\log N)$ on fixing such
an $\epsilon$ as a function of $\theta$. A recurrence of order
$L\le d$ expresses every column from index $L$ onward as a linear
combination of preceding columns, so $L(N)\ge r$ in all cases.
Let $\theta$ increase to the claimed bound.

Rank by itself cannot certify the needed $K$. For example when
$m\ge d+1$ a word with just one 1 at index $d$ gives a reversed
identity in the first $d+1$ rows, hence injectivity on every box.
This example concerns the inference from one matrix, not the
behavior of the specified orbit.
