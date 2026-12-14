# Uniform lower bounds from the heights at the actual corrections

Let $F$ be a first failure and $k$ its total number of even steps.
The exact iteration in check_seed_pade.py implies $F>156000$ and
$k\ge52000$. Write $s_0<\cdots<s_{k-1}$ for the times $a_i$ is even
before $F$, with $s_0=0$, and set $s_k=F=3k+1$.
Define $b'_j=3j-s_j$, the credit just before correction $j$,
and $B=\max_{0\le j<k} b'_j$. Thus
$$
 0\le b'_j\le2j\quad(0\le j<k),\qquad b'_k=-1.
$$
Put $\beta=3/2$ and $c_j=\beta^{b'_j}$ for $0\le j<k$.

For all positive integers $d,h$ satisfying
$$
              4755d+1000h+585B\le1750 k,                      \tag{1}
$$
every nonzero integer vector $(q_0,\ldots,q_d)$ with
$\max|q_j|\le 2^h$ satisfies the explicit inequality
$$
 \max_{d\le i<k}\bigg|\sum_{j=0}^d q_j c_{i-j}\bigg|\ge 2^{-B}. \tag{2}
$$
In particular, a matrix built entirely from the $k$ distinct
correction times has large rank. For $d=\lfloor.06 k\rfloor$, the
matrix $(\beta^{-s_{i-j}})_{d\le i<k,\ 0\le j\le d}$ has rational
rank greater than $.0048k$. A second choice
$d=\lfloor.366k-.124 B\rfloor$, $h=\lfloor.005k\rfloor$
also satisfies (1).

## The terminal integer and the archimedean estimate

Use $y_i=a_i-1$ and the heights
$$
 Z_j=3y_{s_j}\beta^{b'_j}\quad(0\le j\le k).
$$
One correction followed by $s_{j+1}-s_j-1$ zero terms gives
$3y_{s_{j+1}}=\beta^{s_{j+1}-s_j}(3y_{s_j}+1)$. Hence
$$
 Z_0=21,\qquad 8Z_{j+1}=27(Z_j+c_j),\qquad Z_k=2y_F.
$$
All the $Z_j$ and $c_j$ have denominator dividing $2^B$.
With $R=27/8$ and $\lambda=R^{-k}Z_k$,
$$
 Z_i=\lambda R^i-e_i,\qquad
 e_i=\sum_{r=i}^{k-1}R^{i-r}c_r
     =c_i\sum_{r=i}^{k-1}\beta^{s_i-s_r}\le3c_i
 \quad (i<k).
$$
Here $e_k=0$ and $21\le\lambda\le24$ by the same sum at zero.

## Divisibility and descent

Suppose some nonzero $Q(X)=\sum q_jX^j$ makes all the expressions
inside (2) zero, and take one of least degree. Write
$V_i=\sum q_j Z_{i-j}$ for $d\le i\le k$.
Then $8V_{i+1}=27V_i$ for $d\le i<k$. In particular
$2^{3(k-d)-B}\mid V_d$ since $2^B V_k$ is an integer and 27 is odd.

Write all logarithms in base two. For $k\ge52000$ one has
$\log(64k)<.001k$ by integer comparison at 52000 and monotonicity.
Use $.584<\log\beta<.585$ and
$3k-B\ge1.750k-.585B$ as $B\le2k$. Thus
$$
 |V_d|\le24(d+1)2^h R^d<2^{3(k-d)-B}.
$$
So $V_d=V_k=0$. The archimedean estimate gives
$$
 21R^k |Q(8/27)|\le3(d+1)2^h\beta^B.
$$
If $Q(8/27)\ne0$ its absolute value is at least $27^{-d}$, whereas
$$
 k\log R-d\log27>1.752k-4.755d
 \ge h+.585B+.002k.
$$
This contradicts the estimate. We must have $Q=(27X-8)P$ for an
integer polynomial $P$ of degree at most $d-1$. Indeed after clearing
the denominator of the root of $Q$, its leading coefficient is
divisible by 27. Subtract the associated multiple of $27X-8$ and
repeat. Its quotient coefficients satisfy $|p_j|\le2^h$ by descending
induction from $27p_{j-1}=q_j+8p_j$.

Now set $W_i=\sum p_j c_{i-j}$ for $d-1\le i<k$.
The assumed zeros give $8W_i=27W_{i-1}$ for $d\le i<k$. Again
$W_{d-1}$ is an integer divisible by $2^{3(k-d)-B}$, and
$|W_{d-1}|\le d2^h\beta^{2d}<2^{3(k-d)-B}$ because
$b'_j\le2j$. Thus all $W_i$ vanish. Padding $P$ by a zero gives
a solution of lower degree, a contradiction. Since every nonzero
expression in (2) has denominator dividing $2^B$, (2) follows.

## A bound in terms of the local credit variation

Let $M_{ij}=c_{i-j}$ on the indices in (2), and take any rational
basis of rows indexed by $J$. Write
$D_i=\max_{0\le j\le d} b'_{i-j}-\min_{0\le j\le d} b'_{i-j}$.
Then
$$
 \sum_{i\in J}\log(1+(d+1)2^h 3^{D_i})\ge(d+1)\log(1+2^h).
$$
Indeed, (2) makes the row outputs on $J$ injective on the box
$\{0,\ldots,2^h\}^{d+1}$. After division of each row by its
smallest entry and multiplication by $2^{D_i}$, that row has
positive integer entries at most $3^{D_i}$.

For $d=\lfloor .06k\rfloor$ and $h=\lfloor .28k\rfloor$, condition
(1) follows even for $B=2k$. Using $D_i\le 2k$ gives
$$
 |J|>\frac{.06k(.28-1/52000)}{.28+3.17+.001}>.0048k .
$$
Row and column scaling by powers of $R$ carries $M$ to the matrix
of $\beta^{-s_{i-j}}$, proving the stated rank estimate.

## A sharper test from the cumulative number of odd steps

There is also a height test using just $s_d$ and $s_{m-d}$, for
any $d<m\le k$. It gives a stronger unconditional rank bound and
adapts to the actual positions inside a failed prefix.

Let $T_j=s_j-j$ count the odd steps before correction $j$. This
sequence is nondecreasing. Set $t=2/3$, $A_j=t^{T_j}$ and
$U_j=3y_{s_j}A_j$. For $m=k$ use $s_k=F$ as before.
For any positive integer $h$, the following two inequalities suffice
for the matrix
$$
 L=(A_{i-j})_{d\le i<m,\ 0\le j\le d}
$$
to be injective on the integer box $[0,2^h]^{d+1}$:
$$
 \begin{split}
  h+\log(24(d+1))+s_d\log 3 &<s_{m-d},\\
  h+\log(d+1)+d &<s_{m-d}\log\beta .                    \tag{3}
 \end{split}
$$
To see this, $2U_{i+1}=3(U_i+A_i)$, and
$$
 U_i=\lambda_m\beta^i-\eta_i,\qquad
 21\le\lambda_m=\beta^{-m}U_m\le24,
 \quad
 0\le\eta_i=\sum_{r=i}^{m-1}\beta^{i-r}A_r\le3 A_i.
$$
If a polynomial $Q$ as above annihilates the rows, take one of
least degree. Put $V_i=\sum_j q_j U_{i-j}$. Then
$2^{m-d} V_m=3^{m-d} V_d$.
Since $3^{T_d}V_d$ is an integer and $V_m$ has 2-adic valuation at
least $T_{m-d}$, we have
$$
 2^{m-d+T_{m-d}}\mid3^{T_d}V_d,\qquad
 |3^{T_d}V_d|\le24(d+1)2^h 3^{s_d}2^{-d}.
$$
The first inequality in (3) makes the latter strictly smaller than
$2^{s_{m-d}-d}$. So $V_d=V_m=0$.
If $Q(t)\ne0$, the terminal estimate gives
$$
 21\beta^m 3^{-d}\le 3(d+1)2^h t^{T_{m-d}},
$$
contradicting the second inequality in (3), since
$m+T_{m-d}=s_{m-d}+d$. Therefore $Q=(3X-2)P$ with integral
coefficients bounded by $2^h$ as in the preceding descent.
Now $W_i=\sum p_j A_{i-j}$ satisfies $2W_i=3W_{i-1}$ for
$d\le i<m$. As the last nonzero coefficient of $P$ has index
at most $d-1$, $W_{m-1}$ has valuation at least $T_{m-d}$ at 2.
Again $3^{T_d}W_{d-1}$ is an integer divisible by
$2^{s_{m-d}-d}$ and has absolute value at most $3^{T_d}d2^h$.
This also vanishes by (3), contradicting minimality.

At a first failure take $m=k$, $d=\lfloor k/10\rfloor$ and
$h=\lfloor .42k\rfloor$. Then $s_d\le 3d$ by nonnegative
credit and $s_{k-d}\ge k-d$. Inequalities (3) follow from
$.421+.3(1.585)<.9$ and $.521<.9(.584)$. For any basis $J$
of the rows of $L$, the box argument now gives the effective bound
$$
 (d+1)h\le
 \sum_{i\in J}\log\left(1+(d+1)2^h
          3^{\,s_i-s_{i-d}-d}\right).                      \tag{4}
$$
In fact divide row $i$ by $A_{i-d}$ and multiply by
$3^{T_i-T_{i-d}}$. Its entries become positive integers at most
$3^{T_i-T_{i-d}}$. The exponent in (4) counts the actual odd
steps in $[s_{i-d},s_i)$. Since it is at most $2k$, the rank of
$(\beta^{-s_{i-j}})_{d\le i<k,\ 0\le j\le d}$ is at least
$$
 |J|>\frac{.1k(.42-1/52000)}{.42+.001+3.17}>.0116k.
$$
Here $L$ differs from this last matrix only by invertible row
and column scalings.
