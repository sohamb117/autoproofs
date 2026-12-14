# A factor forced by the ordered even times

Let $F$ be the first failure from $(8,0)$, $K=(F-1)/3$, $n=K-1$,
$y_i=a_i-1$, $u_i=y_i\bmod 2$, $\beta=3/2$ and $t=2/3$.
The exact check in check_cyclic_height.py gives $K\ge52000$.
List the times $s_0<\cdots<s_n<F$ with $u_{s_j}=1$, and set $S=s_n$.
We have $s_0=0$, $s_1=1$, $j\le s_j\le3j$, using nonnegative
credit up to the start of each even step. Put $B=\max_j(3j-s_j)$.

Index the polynomial by the number of preceding even steps. Set
$$
 P(X)=11\cdot 3^S+\sum_{j=1}^n 2^{s_j-1}3^{S-s_j}X^j.
$$
There is exactly one primitive irreducible factor $A$ over the integers
with $A(1)$ even, counted with multiplicity and with positive leading
coefficient. Write
$$
  d=\deg A,\quad |A(0)|=c3^m,\quad \operatorname{lc}(A)=2^l.
$$
Then $c\in\{1,11\}$ and, with $V=3K+v_2(y_F)$, we have
$$
 |A(1)|=2^V v,\qquad v\mid \frac{y_F}{2^{v_2(y_F)}3^{F-S-1}},
 \qquad v>0.
$$
The degree satisfies
$$
 d>\max\{.5660K,\ .6022K-.0181B\}
               +\frac{v_2(y_F)\ln 2+\ln v}{\ln 27}.             \tag{1}
$$
The more precise bound below uses all the even times, including their
effect on the valuations of both ends of the polynomial.

## Two polygon constraints

Let $g_1,\ldots,g_n$ be the successive slopes of the lower convex
hull of the points $(j,s_j)$, each repeated for the horizontal length
of its segment. Thus $g_j\ge1$ and $\sum g_j=S$.
Let $p_1,\ldots,p_n$ be the slopes of the lower convex hull of
$(0,0)$ and $(j,s_j-1)$ for $j\ge1$, and let $q_1,\ldots,q_n$
be the slopes of the upper concave hull of $(j,s_j)$.
There are selections of $d$ slopes each from $p$ and $q$ giving
$$
   l=\sum_{i\in I}p_i,\qquad m=\sum_{i\in J} q_i\le3d.        \tag{2}
$$
The first selection includes the slope zero. For either selection,
the number selected of any given rational slope must be divisible
by its reduced denominator.

Define
$$
 J(a)=\frac1\pi\sum_{j=0}^{\infty}
    \frac{\binom{2j}{j}a^{2j+1}}{16^j(2j+1)^2},\qquad
 E=\sum_{i=1}^n J(t^{g_i}),\qquad
 D_d=\sum_{i=n-d+1}^n g_i.
$$
Our joint bound is
$$
 V\ln 2+\ln v \le \ln(1+n/22)+E+
 \min\left\{
     \ln c+m\ln 3,\quad
     l\ln2+\ln(22+n)+D_d\ln\beta
 \right\}.                                                    \tag{3}
$$
For arguments at most $2/3$, the tail of $J$ from index $k$
is at most $(2/3)(1/9)^k/(1-1/9)$.

## The seed and divisibility

The trajectory gives $2y_{i+1}=3y_i+u_i$ and
$$
 3t^F y_F=21+\sum_{j=0}^n t^{s_j},\qquad
 P(1)=2^{F-1}y_F/3^{F-S-1}.
$$
The last $F-S-1$ steps multiply $y$ by $3/2$, so the indicated power
of three divides $y_F$. The coefficient at index 1 is odd, while
the leading coefficient is a power of two. Hence $P$ is primitive.
Since its reduction modulo two is $1+X$, all but one of its
primitive irreducible factors reduce to the constant 1, and one
reduces to $1+X$. This proves the claims about $A$, including the
valuations at 1 and the permitted constant and leading coefficients.

For completeness, for a prime $p$ the lower valuation polygon of a
product is obtained by merging the slopes with multiplicities.
Indeed, for any real $w$ the minimum over the coefficient indices of
$v_p(a_i)+wi$ adds under multiplication. In the product, at the sum
of the two smallest minimizing indices only one pair realizes the
bound. The same applies to the two largest minimizing indices. Thus
for each slope $-w$ the lengths of the minimizing faces add. A
segment between integer points has horizontal length divisible by
the reduced denominator of its slope. Applying this at two gives
the $p_i$, including the unique zero slope since $A$ reduces to
$1+X$. At three the slopes are the negatives of the $q_i$, since
the coefficient valuations are $S-s_j$. Their largest $q_i$ is
at most 3 by $s_j\le3j$. Taking the differences between the endpoint
valuations gives (2).

## Estimating the factor at 1

For any complex $w$ and $r>0$ the mean of
$\ln |r e^{i\theta}-w|$ on the circle is
$\ln\max(r,|w|)$. This follows by the logarithm series for $|w|<r$,
inversion for $|w|>r$, and the integrable logarithmic singularity for
equality, as in HeightFactor.md.

Use $R(X)=X^nP(1/X)/P(0)$, a monic polynomial whose roots are the
reciprocals of those of $P$. Let $\alpha$ range over the roots of
$A$ with multiplicity. The circle identity gives
$$
 \ln |A(1)/A(0)|=\sum_\alpha\ln|1-1/\alpha|
       \le \frac1{2\pi}\int_0^{2\pi}\ln|R(1+e^{i\theta})|\,d\theta .
$$
In fact the right side sums the positive parts of these logarithms
over the roots of the whole polynomial.

For $r=|1+e^{i\theta}|>0$ we have
$$
 \ln|R(1+e^{i\theta})|
 \le \ln(1+n/22)+n\ln r+
          \max_j(-s_j\ln\beta-j\ln r).
$$
The maximum equals $\sum_i \max(0,\ln(t^{g_i}/r))$. To see this,
use the lower convex hull, since the maximum of a linear functional
with negative vertical coefficient occurs there. Along that hull the
successive increments $-g_i\ln\beta-\ln r$ are nonincreasing, so
the maximum from the initial value zero sums the positive increments.
The mean of $\ln r$ is zero. The mean of $\max(0,\ln(a/r))$ is
$$
     \frac2\pi\int_0^a \frac{\arcsin(x/2)}x\,dx=J(a),
$$
since the fraction with $r<x$ is $2\arcsin(x/2)/\pi$.
The series follows by integrating the binomial series and the tail
bound follows from $\binom{2j}{j}\le4^j$.
This proves the first entry of the minimum in (3).

For the other entry we bound $|A(0)|=2^l\prod_\alpha|\alpha|$.
For $r>0$, taking a circle centered at zero gives
$$
 \begin{aligned}
 \sum_\alpha\ln|\alpha|
 &\le d\ln r+\frac1{2\pi}\int_0^{2\pi}
       \ln|P(re^{i\theta})/\operatorname{lc}(P)|\,d\theta-n\ln r\\
 &\le \ln(22+n)+d\ln r+
       \max_j((S-s_j)\ln\beta-(n-j)\ln r).
 \end{aligned}
$$
The maximum in the last line sums $(g_i\ln\beta-\ln r)_+$,
now traversing the lower hull from the right end.
Choose $r=\beta^{g_{n-d+1}}$. The result is
$\ln(22+n)+D_d\ln\beta$, proving (3).

## Explicit constants

Since $s_j\ge j$, the maximum in the estimate for $R$ gives
$E\le nJ(t)$. Also $s_j\ge\max(j,3j-B)$. The latter piecewise linear
graph on $[0,n]$ has slopes 1 and 3 of lengths $B/2,n-B/2$.
Maximizing over the whole graph bounds the maximum over the integer
points, hence
$$
     E\le (B/2)J(t)+(n-B/2)J(t^3).
$$
Using $J(t)<.21356$, $J(t^3)<.09443$ and
$\ln((22+n)/2)<.000196 K$ for $K\ge52000$, (2) and (3) imply (1).
The accompanying rational checks use a lower bound for $\pi$,
geometric tails for the series, and monotonicity of
$\ln((21+K)/2)/K$ above 52000.

