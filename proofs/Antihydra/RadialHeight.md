# Locations of the roots of the height polynomial and divisors from every cut

Suppose the first failure from 8 is at $F$. Set
$y_i=a_i-1$, $u_i=y_i\bmod2$, $m=y_F$, $\beta=3/2$, $t=2/3$,
$D=F-1$ and $K=D/3$. The relation $2y_{i+1}=3y_i+u_i$ starts
at 7. The exact iteration in check_cyclic_height.py gives $F>156000$.
List $D-i$ for $i<F$ with $u_i=1$ in increasing order as
$r_0,\ldots,r_{K-1}$ and set $r_K=F$. Thus $r_{K-1}=D$ and
$r_j\ge3(j+1)$ for $j<K$, by applying nonnegative credit to the
start of the suffix of length $r_j+1$. Write
$L=r_0$, $h=r_1-r_0$, $v=v_2(m)$. In particular $L\ge3$.

Form the integer polynomial and the sparse product
$$
 Y(X)=\sum_{i=0}^{D} y_i X^{D-i},\qquad
 P(X)=(2X-3)Y(X)=14X^F+\sum_{k<K}X^{r_k}-2m.
$$
Let $H$ be any nonconstant integer factor of $Y$ with positive
leading coefficient $a$, absolute constant term $b$ and degree $d$.
Then $a\in\{1,7\}$ and $b\mid 2m/3$.

## Bounds

1. All roots of $Y$ are simple. They can be indexed by the nontrivial
   $F$th roots of unity $\omega$ so that
   $$
    1<\frac{|\alpha_\omega|}{\beta}<1.18^{1/F},\qquad
    |\beta/\alpha_\omega-\omega|<.26/F.                     \tag{1}
   $$
   In particular
   $$
    .024(d/F)^3 < \log\frac{2^d b}{3^d a},
    \qquad 0<2^d b-3^d a<.18a3^d d/F.                        \tag{2}
   $$
   The logarithm is natural.
2. There are integers $0\le e\le L$, $0\le f\le L-1$ with
   $$
    v_2(b)=e(1+v)/L,\qquad v_3(b)=f,\qquad
    3^f\le 2^d b-3^d a.
   $$
   In particular $d3^{d-f}>F/(.18a)$, and $d\ge21$ for $a=1$,
   $d\ge19$ for $a=7$.
3. At each $1\le j\le K$ let
   $$
    R_j(X)=2m-\sum_{k<j} X^{r_k}.
   $$
   The following nonzero resultant satisfies both divisibility and a
   real upper bound, with $A_i=\beta^i 1.18^{i/F}$:
   $$
     b^{r_j}\mid\operatorname{Res}(H,R_j),\qquad
     b^{r_j}\le |\operatorname{Res}(H,R_j)|\le
       a^{r_{j-1}}\left(2m+\sum_{k<j} A_{r_k}\right)^d.         \tag{3}
   $$
   At $j=1$ the valuations at 2 and 3 are exactly
   $(L+h)v_p(b)$ for the respective primes. Another bound using
   both gaps is
   $$
    3^{f(L+h)}\le |\operatorname{Res}(H,(2X)^L-3^L)|
       \le a^L3^{Ld}\left(1+1.18^{L/F}\right)^d.              \tag{4}
   $$

## The complex roots

Write $A(z)=14+\sum_{i<F}u_i t^{i+1}z^{i+1}$. The exact first-failure
identity is $A(1)=2m t^F$. On $|z|\le1$,
$$
    \Re A(z)>13.339,\qquad A(1)<15.729,\qquad |A'(z)|<4.5.
$$
Here are rational checks for these three constants. With $A_{20}$
denoting the truncation after the first 20 steps, the bounds on the
two tails are $2t^{20}$ and $46t^{20}$ for value and derivative.
On the circle write $x=(1+\Re z)/2$ and
$p(x)=14+\sum_{i<20}u_i t^{i+1} T_{i+1}(2x-1)$, with $T_n$
the Chebyshev polynomials, so $p(x)=\Re A_{20}(z)$. If $p_j$
are its monomial coefficients, for $1\le k\le40$ one has
$$
 \sum_{j=1}^{\min(k,20)}p_j\binom{k}{j}/\binom{40}{j}>.032 .
$$
These are the noninitial Bernstein coefficients of $p-p_0$,
by expanding each monomial in the binomial basis on $[0,1]$.
Thus $p\ge p_0$, also bounding the real part in the disk by the
minimum principle. The 40 comparisons and
$p_0-2t^{20}>13.339$, $p(1)+2t^{20}<15.729$,
$A_{20}'(1)+46t^{20}<4.5$ are in check_radial_height.py.

Set $\psi(z)=\log A(z)-\log A(1)$, with the logarithm on the right
half plane. Its real part is nonpositive. The segment between the
two values of $A$ stays in the indicated half plane and has length
at most $2(15.729-14)$. Hence $|\psi|<.26$ and $|\psi'|<.34$.
For each $\omega^F=1$ the map
$z\mapsto\omega\exp(\psi(z)/F)$ takes the closed disk to itself
and has derivative bounded by $.34/F$. It has a unique fixed point
$z_\omega$ there by contraction. All these points are different by
the fixed point equation. The equation gives
$z_\omega^F=A(z_\omega)/A(1)$ and $P(\beta/z_\omega)=0$.
For $\omega=1$ the point is 1. On the circle equality in
$|A(z)|\le A(1)$ requires $z=1$ by $u_0=1$. Hence all the remaining
points yield the claimed roots of $Y$, and (1) follows from
$15.729/13.339<1.18$ and integration of the exponential along the
segment from 0 to $\psi(z_\omega)/F$.

The upper bound in (2) follows by multiplication and convexity of
$1.18^x$ on $[0,1]$. For the lower bound,
$A(1)^2-|A(z)|^2\ge28t(1-\Re z)\ge14t|1-z|^2$ on the disk,
by expanding and keeping just the two cross terms of degrees 0 and 1.
Also $|1-\omega|\le(1+.34/F)|1-z_\omega|$ since $\psi(1)=0$.
Consequently
$$
 -\log|z_\omega|\ge
 \frac{7t|1-\omega|^2}{256F(1+.34/F)^2}.
$$
For $\omega=\exp(2\pi i k/F)$ the chord has length at least
$4\min(k,F-k)/F$ for $0\le k<F$, by concavity of the sine on
$[0,\pi/2]$. The $j$th smallest positive index distance is at
least $j/2$. Thus over any $d$ nontrivial roots the squared chords
sum to at least $4d^3/(3F^2)$. Multiplication by the indicated
constant proves (2).

## The valuations

Here and below normalize $v_p(p)=1$ in an algebraic closure.
At 2, $Y$ has exactly $L$ roots of positive valuation, each
of valuation $(1+v)/L$. At 3 it has $L-1$ such roots, each of
valuation 1. Indeed $y_{F-L-1}$ is odd,
$3\nmid y_{F-L}$ by the last correction, and
$y_i=m(2/3)^{F-i}$ for $F-L\le i\le D$. Thus the coefficients
of degrees $0\le k<L$ have valuations $v+k+1$ at 2 and $L-1-k$
at 3. The coefficient of degree $L$ is odd and the leading
coefficient is a unit at either prime. This gives the asserted
slopes by the valuation polygon rule. To verify the rule, for a
real $w$ the minimum of $v_p(c_i)+wi$ adds under polynomial
multiplication. In the coefficient at the sum of the smallest
minimizing indices exactly one pair attains the predicted minimum,
and the same holds for the largest indices. Factoring into linear
factors gives the horizontal length of the minimizing face as the
number of roots of valuation $w$.

Selecting the roots for $H$ proves the formulas for $v_2(b),v_3(b)$.
Since $f\le d$, $3^f$ divides the positive difference in (2).
For the degree cutoffs the checker compares the least positive residue
of $-a3^d$ modulo $2^d$ with $.18a3^d d/156000$ in each smaller
degree.

At a root $\alpha$ of $H$ one has
$$
 R_j(\alpha)=\alpha^{r_j}\left(
  14\alpha^{F-r_j}+\sum_{j\le k<K}\alpha^{r_k-r_j}\right).
$$
This is nonzero since the sum of all $|\alpha|^{r_k-F}$ is less
than 2 by (1). For any prime $p$, roots of nonnegative valuation
contribute at least $r_j v_p(\alpha)$ to the valuation of the product
of the $R_j(\alpha)$. For a negative valuation the leading term of
$R_j$ is uniquely dominant and contributes $r_{j-1}v_p(\alpha)$.
The sum of the negative root valuations is $-v_p(a)$ by primitivity,
using the same minimum rule with $w=0$. Indeed $Y$ is primitive
since it has coefficients 7 and 11. The leading factor
$a^{r_{j-1}}$ of the resultant cancels this negative contribution.
The remaining sum of positive root valuations is $v_p(b)$.
This proves (3), with the upper bound from (1).

For $j=1$ the parenthesis has unit constant term. At 2 and 3 the
unit roots contribute zero to $v_p(R_1(\alpha))$ since $p\mid 2m$.
This gives exact valuations. Finally $P(\beta)=0$ gives
$v_3(2m-\beta^L)=L+h$. For each root with $v_3(\alpha)=1$
one thus has $v_3(\alpha^L-\beta^L)\ge L+h$. These differences
are nonzero by (1), proving (4).

## Exact orders at three using all the reversed exponents

For any $l\ge2$ let $J$ be the first of
$r_0,\ldots,r_K$ not divisible by $l$. This exists since the last
two exponents are consecutive. Write $q=l/\gcd(l,J)$, $\Phi_l$ for
the cyclotomic polynomial, and $\varphi(l)$ for its degree. Put
$\delta(n)=1$ if $n$ is a positive power of 3 and zero otherwise.
Then
$$
 T_l=\left|\operatorname{Res}\left(\Phi_l(X),2^D Y(\beta X)
                   \right)\right|>0,
 \qquad
 v_3(T_l)=(J-1)\varphi(l)
       +\delta(q)\frac{\varphi(l)}{\varphi(q)}-\delta(l).       \tag{5}
$$
It also satisfies
$$
 T_l\le (4m\cdot2^D/3)^{\varphi(l)} /\Phi_l(1).
$$

Indeed $Y(\beta\zeta)\ne0$ by (1) for a primitive $l$th root
$\zeta$. At three, for a root of unity $w\ne1$ of order $n$,
$v_3(1-w)=\delta(n)/\varphi(n)$. If $n$ has a prime-to-three
factor greater than one, a power of $w$ of that order cannot reduce
to 1 by the geometric sum formula. For $n$ a power of three, all
the primitive roots reduce to 1 and give the same valuation by the
same formula applied to unit exponents. Their product of differences
from 1 is $\Phi_n(1)=3$. This proves the valuation and in particular
bounds it by $1/2$. Subtracting $P(\beta)$ from $P(\beta\zeta)$ gives
$$
   3(\zeta-1)Y(\beta\zeta)=
     \sum_{k=0}^{K} c_k\beta^{r_k}(\zeta^{r_k}-1),
       \qquad c_K=14,\quad c_k=1\ (k<K).
$$
At three the summand for $J$ has valuation
$J+\delta(q)/\varphi(q)$, strictly lower than for every later term.
Taking the product gives (5). The upper bound uses
$\sum c_k\beta^{r_k}=2m$ and the triangle inequality.

## Simultaneous bound for arbitrary integer combinations

For $V(X)=\sum_{i=0}^{n} v_i X^i$ with real coefficients and $n<F$,
set $\|V\|_\beta^2=\sum_i v_i^2\beta^{2i}$. Then
$$
 (2-e^{.26n/F})\sqrt F\|V\|_\beta
 \le\left(|V(\beta)|^2+\sum_{Y(\alpha)=0}|V(\alpha)|^2\right)^{1/2}
 \le e^{.26n/F}\sqrt F\|V\|_\beta.                           \tag{6}
$$
In particular, take any integers $q_1,\ldots,q_K$ with at least
one nonzero and set
$$
 V=\sum_{j=1}^K q_j R_j,\qquad
 c=\sum_{j=1}^K q_j,\qquad c_k=\sum_{j>k}q_j\quad(0\le k<K).
$$
Here $V$ has degree $n=r_{j_*-1}$ for $j_*$ the largest index with
$q_{j_*}\ne0$. For each $p\mid b$, write $\mathcal A_p$ for the
multiset of positive valuations of the roots of $H$ at $p$ and define
$$
 M_p=\sum_{w\in\mathcal A_p}
      \min_{j:q_j\ne0}\big(v_p(q_j)+w r_j\big).
$$
For $p=2,3$ the multisets are explicit from the formulas above.
If $H$ and $V$ have no common root, then
$$
 d a^{-2n/d}\prod_{p\mid b}p^{2M_p/d}
     +\left(2mc-\sum_{k<K}c_k\beta^{r_k}\right)^2
 \le F e^{.52 n/F}
     \left(4m^2 c^2+\sum_{k<K} c_k^2\beta^{2r_k}\right).       \tag{7}
$$
For $H=Y$, it suffices that $V$ is nonzero on the roots of $Y$.
An explicit sufficient condition for any $H$ is that some
$0\le i\le n$ satisfies
$|v_i|\beta^i>\sum_{k\ne i}|v_k|A_k$ by (1). Alternatively,
for integer coefficients the common root condition is tested by
a rational polynomial gcd.

To prove (6), include $\alpha_1=\beta$ in the indexing by $\omega$.
For $s_\omega=-\psi(z_\omega)$ the sample vector has components
$$
 V(\alpha_\omega)=\sum_{k\ge0}\frac{s_\omega^k}{k!}
        \sum_{i=0}^n v_i\beta^i(i/F)^k\bar\omega^i ,
$$
where the zeroth powers are 1. By orthogonality the vector of inner
sums at $k=0$ has Euclidean norm $\sqrt F\|V\|_\beta$, and for
$k\ge1$ the corresponding norm is at most $(n/F)^k$ times this.
The norm of the tail is therefore at most $e^{.26n/F}-1$ times
the norm of the first vector. This gives both sides of (6).

For positive root valuations, (3)'s pointwise factorization gives
$v_p(V(\alpha))\ge\min_j(v_p(q_j)+r_j v_p(\alpha))$ with zero
coefficients omitted. At all remaining roots use
$v_p(V(\alpha))\ge n\min(0,v_p(\alpha))$. As before the leading
power $a^n$ compensates for all negative valuations. Thus
$|\operatorname{Res}(H,V)|\ge\prod_{p\mid b}p^{M_p}$.
Apply the arithmetic-geometric mean to the $d$ values
$|V(\alpha)|^2$ for $H$ and retain the additional value at
$\beta$. The upper bound in (6) squared now gives (7).
