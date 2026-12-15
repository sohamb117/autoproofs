# Eliminating many corrections at once on sparse scales

Let $y_0=7$, $2y_{i+1}=3y_i+u_i$ with $u_i=y_i\bmod 2$,
and $E(N)=\sum_{i<N}u_i$. Use base-two logarithms.

**Claim.** For integer $R\ge16$, put $p=\lceil\sqrt R\rceil$,
$W=R^{100p}$. Then
$$
 \#\{j\ge0:E(2^{j+1})-E(2^j)\le R\}\le W^{15}. \tag{1}
$$
Only the number of exceptional scales is bounded. In particular, for every
$J\ge 2W^{15}$ one has $E(2^J)\ge JR/2$. This gives
$$
 E(N)\gg \log N
 \left(\frac{\log\log N}{\log\log\log N}\right)^2
$$
by taking $J=\lfloor\log N\rfloor$ and, for sufficiently large $J$,
$R=\lfloor(\log J/(10000\log\log J))^2\rfloor$.
The explicit statement (1) avoids any need for an implicit threshold.

The method uses small exterior powers only. When many independent lattice
vectors are available at low cost, we eliminate a batch of coordinates.
In the remaining case we use the grid nonvanishing result from
[J.-H. Evertse and R. G. Ferretti, *A further improvement of the
Quantitative Subspace Theorem*, Proposition 12.1](https://arxiv.org/pdf/1008.2340).
The use of different weights in different blocks follows the idea in
[R. Stephan, §3.1](https://arxiv.org/pdf/2611.16536). The argument below
constructs the needed polynomial directly.

## 1. Lattice and descent

Set $\eta=1/W$, $\epsilon=W^{-4}$, $M=W^{12}$, $A=W^{40}$,
$n_0=A^{10M}$. Take one of the scales in (1) with $n=2^j\ge n_0$.
At stage $h$ let $t=R^{5h}/W$. We keep integer data
$$
  3^n b+\sum_{i=1}^{d-1} w_i c_i\equiv0\pmod{2^n},
  \qquad w_i=2^{s_i}3^{n-s_i},\qquad 0\le s_1<\cdots<s_{d-1}<n,
$$
$$
 2^{(.58-t)n}\le |b|\le 2^{(.61+t)n},
 \qquad |c_i|\le 2^{tn},\qquad d-1\le R-hp. \tag{2}
$$
Initially take $s_i$ to be the hit offsets in $[n,2n)$, $c_i=1$,
$b=3y_n$. This follows by iteration and multiplication by three.
The size bounds follow from $7(3/2)^n\le y_n\le 8(3/2)^n$ and
$.58<\log(3/2)<.60$ (raise to the power 50).
At every stage $h\le p$, $t\le W^{-1/2}$, and $d=1$ is impossible
since $b$ would be a nonzero multiple of $2^n$.

Use the lattice of **all** solutions in $(b,c_1,\ldots,c_{d-1})$
of this one congruence, with norm
$$
 \max(2^{-.61n}|b|,\max_i|c_i|).
$$
The congruence has index $2^n$ by oddness of $3^n$. The lattice after
diagonal scaling to ordinary sup norm has determinant $2^{.39n}$.
Thus its successive minima $\lambda_i$ satisfy
$$
 1\le\lambda_1,\qquad \prod_{i=1}^d\lambda_i\le 2^{.39n}. \tag{3}
$$
For the lower bound use integrality of $c_i$, or $2^n\mid b$ if
all vanish. For the upper bound use Minkowski's second theorem in
the form $\mathrm{vol}(K)\prod\lambda_i\le2^d\det\Lambda$
for a full lattice and an origin-symmetric convex body with interior,
here the closed unit cube of volume $2^d$.

Put $q=t+2p\eta\le4Rt$. Any independent list of lattice vectors of
norm at most $2^{qn}$ projects independently onto the tail coordinates.
Otherwise take a minimal dependent list of projections of size $l$.
Its rank is $l-1$. Cofactors on $l-1$ independent rows give a nonzero
integer combination with zero tail and
$0<|b|\le l!2^{(.61+lq)n}<2^n$, impossible.
The empty minor equals 1. Here and below $(R+1)!<2^{\eta n}$ and
$(R+1)q<.01$ follow from the parameters.

Suppose there are $2p$ such independent vectors. Select $2p$ tail
rows giving an invertible square matrix $D$ of their projections.
Treat the vectors as columns and multiply on the right by
$\operatorname{adj}(D)$. Each new column has just one nonzero selected
row, equal to $\det D$. To ensure a large first coordinate, include
the vector of (2) as the first of the original independent vectors
(extend within the span of short vectors). Writing $b'$ for the row
of new first coordinates, $b'D=(\det D) b_{\rm old}$.
Hence some new column has first coordinate of magnitude at least
$2^{(.58-t-q)n}/(2p)$. Its first coordinate is at most
$(2p)!2^{(.61+2pq)n}$ in absolute value and every tail coordinate at
most $(2p)!2^{2pqn}$. Discard the $2p-1$ selected zero rows in
this column. These estimates imply (2) at $h+1$ since
$t+2pq+2\eta<R^5t$. Discarding at least $p$ rows ensures termination
of this descent.

At termination fewer than $2p$ independent vectors have norm at most
$2^{qn}$. Among the $2p$ half-open intervals
$(2^{(t+i\eta)n},2^{(t+(i+1)\eta)n}]$, $0\le i<2p$, one contains
no minimum. At its left endpoint there are $k\ge1$ minima at or below
it by (2), and $k<d$ by tail independence. Thus
$$
 1\le k<2p,\qquad \lambda_k/\lambda_{k+1}\le2^{-\eta n}. \tag{4}
$$

## 2. Hyperplanes and grids

Change coordinates to $x=(3^nb,w_1c_1,\ldots,w_{d-1}c_{d-1})$.
Let $T$ be the rational span of the first $k$ successive-minimum
vectors in these coordinates. It contains the current vector from (2)
by (4) and the choice of the interval. The projection to tail
coordinates has rank $k$. Choose $k$ independent tail rows.
By Cramer's rule the first row on $T$ is a linear combination of
these rows with coefficients of size at most the Euclidean norm
of the primitive integral Plücker vector of $T$, denoted $H_2(T)$.
Applying this to (2) gives
$$
 H_2(T)\ge 2^{(.58-2t)n}/k\ge2^{n/2}. \tag{5}
$$
This uses $w_i\le3^n$.

Let $D_i$ be the coordinate scales $3^n2^{.61n},w_1,\ldots,w_{d-1}$,
indexed here from 1 to $d$. There is a permutation $\pi$ of the
rows and a list of independent lattice vectors $z_j$ in $x$ coordinates,
preserving all initial spans, such that
$$
 |(z_j)_{\pi(i)}|\le D_{\pi(i)}2^{2d}\min(\lambda_i,\lambda_j).
 \tag{6}
$$
To see this divide rows by their scales. Starting from the independent
minimum vectors $g_j$, use real column elimination. At step $j$
subtract multiples of earlier reduced columns to zero their pivot
rows in order, then take a largest absolute entry as the new pivot.
Each subtraction at most doubles the sup norm, so reduced columns
$f_j$ have norm at most $2^{j-1}\lambda_j$. Write $f_j$ as $g_j$
plus a real combination of the earlier $f_i$. Adding integer multiples
of $g_{j-1},\ldots,g_1$ in that order to $g_j$ permits all its earlier
$f_i$ coefficients to be rounded into $[-1/2,1/2]$, by triangularity.
The resulting columns retain their lattice membership and spans.
Row $\pi(i)$ sees only terms up to $\min(i,j)$, giving (6) after
restoring the scales.

Put $a=d-k$ and $N=\binom d k\le(R+1)^{2p}<W$. Take all wedges
of $a$ distinct $z_j$ except the last one indexed by
$J_* =\{k+1,\ldots,d\}$. They form a basis of a rational hyperplane
$F$ in $N$ variables. Indeed wedging with a basis wedge of $T$
annihilates exactly their span, and the primitive normal has the
primitive Plücker coordinates of $T$ up to signs and permutation.
Thus $H_2(F)=H_2(T)$, using the Euclidean norm of the primitive
integer normal. Let $\Gamma$ consist of all combinations of this
basis with integer coefficients of magnitude at most $N/\epsilon$.

At the three places take ordinary absolute value and
$|p|_p=1/p$. Use coordinate forms at infinity and 3, and at 2
replace the first coordinate by the sum. On wedge space use the
induced forms $L_{v,I}$ (the minors on row set $I$), in a fixed
ordering independent of the scale. The matrices and their inverses
have entries $0,\pm1$, by expansion along the unchanged rows.

For each $x\in\Gamma$ we have $|L_{v,I}(x)|_v\le 2^{n b_{v,I}}$
with the following exponents.

* At 2 take sums over $I$ of the list $(-1,-s_1/n,\ldots,-s_{d-1}/n)$.
* At 3 take sums of $(-\log3,-(1-s_1/n)\log3,\ldots,-(1-s_{d-1}/n)\log3)$.
* At infinity sum $(\log D_{\pi(i)}+\log\lambda_i)/n$ over
  $\pi(i)\in I$. Subtract $\eta$ if $I=\pi(J_*)$. Add
  $\eta/(2N)$ in every case.

The finite bounds follow from divisibility and the ultrametric
inequality. At infinity each determinant term obeys the row bounds
in (6), and for the special row set at least one column has index
at most $k$, giving the extra saving in (4). The factor
$2^{2d^2}d!N^2/\epsilon$ is at most $2^{n\eta/(2N)}$ by $n\ge n_0$.
All exponents have absolute value at most $W$ by (3).
Each row occurs $\binom{d-1}{a-1}$ times. Before the special saving
and the added error, the total over the three places and all wedge
coordinates equals
$$
 \binom{d-1}{a-1}\left(-.39+n^{-1}\sum_i\log\lambda_i\right)\le0.
$$
Therefore
$$
 \sum_v\overline b_v\le-\eta/(2N),\qquad
 \overline b_v=N^{-1}\sum_I b_{v,I}. \tag{7}
$$

## 3. Excluding many separated scales for the same pair $(d,k)$

Suppose $M$ scales $n_h$ have the same terminal $d,k$, with
$n_{h+1}\ge A n_h$, $n_1\ge n_0$. Here $h$ numbers the scales,
independently of the earlier descent index. Give each block of $N$
variables degree $r_h=n_M/n_h$, an integer since all scales are
powers of two. Set $S=\sum r_h\le 2r_1$.
A monomial with exponents $j_{hI}$ is bad at $v$ if
$$
 \sum_{h,I} b_{hv,I} j_{hI}/r_h >
 \sum_h \overline b_{hv}+M\eta/(12N).
$$
For a uniformly random monomial of these multidegrees the blocks
are independent. Each block contribution has mean
$\overline b_{hv}$ by symmetry and lies in $[-W,W]$.
Hoeffding's inequality for independent real random variables in
intervals of lengths $l_i$ gives upper tail at most
$\exp(-2u^2/\sum l_i^2)$ at distance $u>0$ above the mean.
Here this is at most $\exp(-M\eta^2/(288N^2W^2))<1/100$.

Construct a nonzero integral polynomial $P$ of these multidegrees
with no bad monomials in each corresponding system of forms.
In each system impose vanishing of bad coefficients after expressing
the polynomial in the $L_{v,I}$. For $V$ monomials there are fewer
than $V/10$ homogeneous integral equations. Each column of each
change of coordinates has coefficient absolute sum at most $N^S$
by expanding the substituted monomial. Also $V\le N^S$ since words
of length $r_h$ on $N$ letters cover all monomials in a block.
Take original coefficients in $[0,(2N)^{2S}]\cap\mathbb Z$.
Each equation takes at most $(2N)^{6S}$ values, so pigeonholing
and subtracting gives the desired nonzero polynomial with
$H_2(P)\le(2N)^{3S}$, using the Euclidean norm of its primitive
coefficient vector.

Apply Evertse–Ferretti Proposition 12.1 with $m=M$, $N$ as above
and $0<\epsilon=W^{-4}\le1$. Both $M,N\ge2$, the multidegrees
are positive, and successive ratios are at least
$A\ge 2M^2/\epsilon$. The hyperplanes $F_h$ have dimension $N-1$
and the grids are exactly those of size $N/\epsilon$ in their bases.
The remaining required inequality is
$$
 H_2(F_h)^{r_h}\ge
 (e^S H_2(P))^{(N-1)(3M^2/\epsilon)^M}.
$$
By (5) its left side has logarithm at least $n_M/2$.
The logarithm on the right is at most
$2r_1(2+3\log(2N))W(3W^{28})^M<n_M/2$ since
$n_1\ge W^{400M}$. The proposition gives nonzero grid points $x_h$
and a nonzero value $Z$ of a factorial-normalized mixed derivative
of $P$ there, of block orders $l_h$ with
$\sum_h l_h/r_h\le 2M\epsilon$.

The value $Z$ is an integer by the binomial theorem. At each place
express $P$ in its corresponding forms and take the specified
coefficient in the Taylor expansion around the grid points.
Each differentiated factor removes one exponent contribution
bounded in magnitude by $W n_h$. The remaining factors are
estimated at the grid points. The forms have integral coefficients,
so no loss occurs at finite places. At infinity the transformed
polynomial has coefficient absolute sum at most $(2N)^{4S}$
and expansion costs at most $(1+N)^S$ apart from the grid bounds.
Thus for each $v$,
$$
 \log|Z|_v\le n_M\left(\sum_h\overline b_{hv}
 +M\eta/(12N)+2WM\epsilon\right)
 +\mathbf1_{v=\infty} 5S\log(2N).
$$
Summing and using (7) gives at most
$$
 n_M M\left(-\eta/(4N)+6W\epsilon\right)+5S\log(2N)<0,
$$
since $N<W$, $S\le2n_M/n_1$ and $n_1\ge n_0$.
This is impossible for a nonzero integer, for which
$|Z|\,|Z|_2\,|Z|_3\ge1$.

## 4. Counting

There are at most $(R+1)^2$ possible pairs. For any pair greedily
take the earliest remaining scale, discarding scales in $[n,An)$
after each choice. Each choice accounts for at most
$1+\log A$ dyadic scales and fewer than $M$ choices are possible.
At most $1+\log n_0$ earlier scales were omitted. The resulting bound
$1+10M\log A+(R+1)^2 M(1+\log A)$ is below $W^{15}$,
proving (1).

The count does not locate the last exceptional scale. The bound
on $E(N)$ is sublinear and does not prove $3E(N)\ge N$.
