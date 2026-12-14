# A height bound on simultaneous shifts of the seed-eight correction word

Write $y_i=a_i-1$, $u_i=y_i\bmod 2$. An even step contributes a
one. Let $N\ge156000$ be any time on the arithmetically continued
orbit, in particular a possible first failure. The quantities below
are integers.
$$
 m=4\lceil N/32\rceil,\quad a=N-3m,\quad
 d=\lfloor.364N\rfloor,\quad l=\lfloor.058N\rfloor,\quad
 H=2^{\lfloor.006N\rfloor}.
$$
Define the set of rows and the matrix
$$
 I=[a-2m+l,a)\cup[a+l,N),\qquad
 M_{ij}=u_{i-j}\quad(i\in I,\ 0\le j\le d).
$$
For any row $i$ write $k_i=\sum_{j=0}^d u_{i-j}$.

**Claim.** For every nonzero vector $q$ of $d+1$ integers with
$\max|q_j|\le H$,
$$
 \sum_{i\in I}\left|\sum_{j=0}^d q_j u_{i-j}\right|\ge1. \tag{1}
$$
In particular $\operatorname{rank}_{\mathbb Q}M>.35N$. There is a
subset $J\subset I$ of size equal to this rank such that
$$
 \prod_{i\in J}(1+H k_i)\ge(H+1)^{d+1}. \tag{2}
$$
At a first failure, the row counts additionally satisfy
$k_i\le\lfloor(N-i+d-1)/3\rfloor$, by taking the full suffix starting
at $i-d$.

## Proof of (1)

Use $\beta=3/2$, $t=2/3$, and base-two logarithms. We have
$\log(1024N)<N/5000$ by checking at 156000 and monotonicity of the
ratio to $N$. Also $.584<\log\beta<.585$, and $a-2m+l\ge d$.

Suppose an integer polynomial $Q(X)=\sum_{j=0}^d q_j X^j$ with
coefficients as above gives zero on all rows. Choose one of least
degree among the nonzero such polynomials. For $i\ge d$ write
$$
 z_i=\sum_{j=0}^d q_j y_{i-j},\qquad
 w_i=\sum_{j=0}^d q_j u_{i-j}=2z_{i+1}-3z_i.
$$
If $Q(t)=0$ then $Q=(3X-2)R$ with $R$ integral by the rational
root theorem and polynomial division. Explicitly, the leading
coefficient is divisible by three on clearing denominators in the
root identity. Subtract the corresponding multiple of $3X-2$
and repeat. Starting with the top coefficient and working down,
$3r_{j-1}=q_j+2r_j$ gives $|r_{j-1}|\le H$. With
$b_i=\sum_j r_j u_{i-j}$, one has $2b_i=3b_{i-1}$ for $i\in I$.
On either component $[L,U)$ this gives $2^{U-L}\mid b_{L-1}$.
All indices exist since $\deg R\le d-1$. As $|b_{L-1}|\le dH<
2^{2m-l}$, all $b_i$ vanish there. This contradicts minimality,
so $Q(t)\ne0$.

The exact seed gives
$$
 y_s=\lambda\beta^s-\rho_s,\quad
 \lambda=7+\tfrac13\sum_{j\ge0} t^j u_j,\quad
 \rho_s=\tfrac13\sum_{j\ge0}t^j u_{s+j}\in[0,1].
$$
Since $|Q(t)|\ge3^{-d}$, the terminal value satisfies
$$
 |z_N|\ge7\beta^N3^{-d}-(d+1)H>0.
$$
Indeed $.584-1.585\cdot.364>.006+1/5000$. On the right
component of $I$ the recurrence gives $z_N=\beta^{3m-l}z_{a+l}$.
Change the sign of $Q$ if needed so $z_{a+l}>0$.

Set
$$
 X=2^l z_{a+l},\qquad Y=3^l z_a,\qquad
 W=X-Y=\sum_{j<l}2^j3^{l-1-j}w_{a+j}.
$$
The homogeneous recurrences on the two components give
$2^{3m}\mid X$ and $3^{2m}\mid Y$. The positive rational argument
in [SeedPade](SeedPade.md), (2)–(3), applies to all integers $X>0$
and $Y$, since it chooses the parity of the Padé index according to
the sign of $X-Y$. Use $(c,d)=(2,1)$ in that table, with $h=m/2$
even and greater than 150. This gives
$$
 1\le16m(2^{-3.725m}X+2^{-1.021m}|W|).
$$
But $y_s\le8\beta^s$ and $\sum_{j\ge0}t^j=3$, so
$X\le24H\beta^a 3^l$, $|W|\le (d+1)H 3^l$.
Each term including $16m$ is strictly below $1/2$ since
$$
 3.725/8>.585(5/8)+.006+1.585\cdot.058+1/5000,
 \qquad
 1.021/8>.006+1.585\cdot.058+2/5000.
$$
Here $m\ge N/8$, $a\le 5N/8$ and $\log(1024N)<N/5000$
absorb the prefactors. This proves (1).

## Counting the outputs of the integer map

On $\{0,\ldots,H\}^{d+1}$ distinct inputs have distinct outputs
by (1) applied to their difference. Choose any row basis $J$.
The entries on these rows determine the output, and entry $i$ is an
integer in $[0,H k_i]$. This proves (2). With $r=|J|$, taking logs gives
$$
 r\ge\frac{(d+1)\log(H+1)}{\log(H(d+2))}
 >\frac{.364N(.006-1/156000)}{.006+1/5000}>.35N .
$$
In particular there are $r$ pairs of distinct row and column indices
with $u_{i-j}=1$, by one nonvanishing permutation term of a nonzero
minor. A fixed even step at time $s$ occurs only at rows in
$[s,s+d]\cap I$. This accounts for at most
$\max(3m-l,d+1-l)<.32N$ pairs, using the omitted interval if the
intersection meets both components.
