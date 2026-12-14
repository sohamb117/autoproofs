# A simultaneous bound for sums of offsets in different prefixes

Use $y_i=a_i-1$ and $u_i=y_i\bmod2$ as in CyclicHeight.md.
For a first failure $F$, let
$$
 t=2/3,\quad D=3^F-2^F,\quad
 L=\lceil\log_2(32F)\rceil,\quad
 \lambda=\lceil\sqrt{FL}\rceil,\qquad H=2^\lambda.
$$
All polynomial indices below are in $\mathbb Z/F\mathbb Z$, with
integer coefficients in the ring $\mathcal R=\mathbb Z[X]/(X^F-1)$.
For each $0\le n\le F$ set
$$
      B_n=X^{-n}\left(14+\sum_{0\le i<n}u_i X^{i+1}\right).
$$
Thus the coefficient positions record offsets of even times from
the end of this prefix, with the extra term at offset $-n$.

Choose $r\ge2$ and any $r-1$ pairs $0\le m_i<n_i\le F$.
The pairs can repeat. Put
$$
        G_i=B_{n_i}-B_{m_i},\qquad h_i=2(y_{n_i}-y_{m_i})
             \qquad (1\le i<r).
$$
Alternatively one may use $G_i=B_{n_i}$ and $h_i=2y_{n_i}$ for
any of the indices. Require
$$
          h_i\ge3H,\qquad 3H\prod_{1\le i<r} h_i\le D.           \tag{1}
$$
Define $r$ positive integers
$$
    c_j=\lfloor\log_3(h_{j+1}/H)\rfloor\quad(0\le j<r-1),
    \qquad c_{r-1}=\left\lfloor\log_3
       \frac{D}{H\prod_{1\le i<r}h_i}\right\rfloor.
$$
Let $c=\max c_j$ and $S_i$ be the support of $G_i$, so in the
difference case only offsets with unequal coefficients remain.

**Bound.** For every set of choices satisfying (1),
$$
 \left|\bigcup_{j=0}^{r-1}
  \left(\{0,\ldots,c-1\}+ S_1+\cdots+S_j\right)\right|
                  > F-(2r+2)\lambda.                          \tag{2}
$$
The sum for $j=0$ uses no $S_i$. In fact the same lower bound
holds for a rational rank, as follows.

For $0\le k<c$ take $P_k$ with coefficients in $\{-1,0,1\}$,
degree at most $k$, and $P_k(t)=3^{-k}$, by the construction in
CyclicHeight.md. Use as columns the $F$ coefficients in $\mathcal R$ of
$$
    X^a P_{c-c_j}(X)\prod_{1\le i\le j}G_i(X),
       \qquad 0\le a<c_j,\quad 0\le j<r.                     \tag{3}
$$
Every nonzero integral combination of these columns with coefficients
of magnitude at most $H$ has a nonzero entry. The rank of (3) is
greater than $F-(2r+2)\lambda$.

## Proof

The seed equations give $B_n(t)\equiv 2y_n\pmod D$ because
$t^F\equiv1$ and both 2 and 3 are invertible modulo $D$.
Thus $G_i(t)\equiv h_i$. Suppose a relation as above exists.
Write its coefficient polynomials in the $r$ blocks as $Q_j$
of degrees at most $c_j-1$. Choose a nonzero relation with minimal
maximum degree among these polynomials. Evaluation at $t$ modulo $D$
and multiplication by $3^{c-1}$ give
$$
   N=\sum_{j=0}^{r-1} b_j \prod_{1\le i\le j}h_i\equiv0\pmod D,
       \qquad b_j=3^{c_j-1}Q_j(t)\in\mathbb Z.
$$
With $Z_j=H3^{c_j}$, one has $|b_j|<Z_j$ by the finite geometric
series, $Z_j\le h_{j+1}$ for $j<r-1$, and
$Z_{r-1}\prod_{i<r}h_i\le D$. Since the $b_j$ are integers,
$$
 |N|\le\sum_{j<r-1}(h_{j+1}-1)\prod_{1\le i\le j}h_i
       +(Z_{r-1}-1)\prod_{1\le i<r}h_i
       =Z_{r-1}\prod_{1\le i<r}h_i-1 < D .
$$
Thus $N=0$. Taking residues modulo $h_1$ gives $b_0=0$.
Divide by $h_1$ and repeat to see that every $b_j=0$.
All the $Q_j$ are therefore divisible by $3X-2$ over the integers.
Division preserves the coefficient bound, by descending from the
highest degree in $3q'_{i-1}=q_i+2q'_i$.
Multiplication by $3X-2$ is injective in $\mathcal R$, since it is
coprime over the rationals to $X^F-1$. Hence division gives a
relation of smaller maximum degree, a contradiction.

Write $M=\sum c_j$ and $R$ for the rank. Since $3^{F-1}<D<3^F$,
$$
     F-1-r(\lambda+1)< M<F.
$$
Each $G_i$ has coefficient absolute sum at most $2(F+14)\le 32F$.
The absolute sum for each $P_k$ is at most $F$.
In a fixed row the absolute sum over columns in a single block
is bounded by $F(32F)^j$, since the $c_j$ shifts use distinct
coordinates of the same vector. Over all blocks it is at most
$F r(32F)^{r-1}$. The output in one row on the integral box
$[0,H]^M$ therefore takes at most
$1+H F r(32F)^{r-1}\le H(32F)^{r+1}$ values as $r\le M<F$.
Outputs on $R$ independent rows distinguish all the inputs by the
proved relation bound. Consequently
$$
      M\lambda\le R(\lambda+(r+1)L),\qquad
      M-R\le (r+1)FL/\lambda\le(r+1)\lambda .
$$
This gives $R>F-(2r+1)\lambda-r-1$.
When $F>(2r+2)\lambda$, we have $\lambda\ge r+1$
since $\lambda^2\ge F$. Otherwise the rank claim follows from
$R\ge1$. This proves the rank estimate. Every nonzero row of (3)
belongs to the union in (2), which proves (2).
