# Uniform high-power summability for first-failure Fourier coefficients

Logarithms are to base 2. We use the matrix argument of
[MatrixScaleBound](MatrixScaleBound.md) and the ordered forests of
[FirstPassageFourier](FirstPassageFourier.md). The main changes are
a dyadic divisibility argument for the large rational heights and
an encoding by recursive bisection of low-cost frequency paths.

Let $s\ge2$, $m\ge1$, $s\le3m$, $L=3m+s$.
Take a word $u_0,\ldots,u_{L-1}$ uniformly among those with $m$
ones for which the slot count, starting at $s$ and changing by
$3u_i-1$, first reaches zero at $L$. Write
$$
 X=\sum_{i=0}^{L-1}2^i3^{-i-1}u_i\pmod {2^L},
 \qquad A(h)=\mathbb E\exp(2\pi i hX/2^L).
$$
All negative powers of three in residues denote modular inverses.
Any affine transform of $X$ with odd multiplier has the same Fourier
magnitudes up to permutation within each conductor.

**Theorem.** For $P=2^{230}$,
$$
 \sum_{h=1}^{2^L-1}|A(h)|^P < 2^{-100}. \tag{1}
$$
Consequently the sum of $P$ independent copies of $X$ has probability
between $(1-2^{-100})2^{-L}$ and $(1+2^{-100})2^{-L}$ at
**every** residue, by Fourier inversion. This also holds for sums
of independent odd affine transforms of the law, by Hölder.

## 1. A separation estimate for frequency paths

Consider any path $r_0=0$, $r_1=-1/2$, $r_i\in[-1/2,1/2)$,
$2r_{i+1}-3r_i\in\mathbb Z$. Then $r_i=M_i/2^i$ with $M_i$
odd for $i\ge1$. Put $e_i=2r_{i+1}-3r_i\in\{0,\pm1,\pm2\}$.
We claim that at most $B^{32}$ scales $n=4^j$ in any finite path
with $4n$ available have
$$
 \#\{i\in[n,4n):e_i\ne0\}\le B-1 \qquad(B\ge32\text{ integral}). \tag{2}
$$
In fact the paths can be chosen independently at every scale.

Here are the substitutions in the proof of MatrixScaleBound, to
specify the quantitative dependence and the change of place.
Use its parameters with $D=B$. Iterating
$M_{i+1}=3M_i+2^i e_i$ gives the congruence
$$
 b+\sum_{i=1}^{d-1} w_i c_i\equiv0\pmod {3^{3n}},
 \quad w_i=2^{n+s_i}3^{3n-1-s_i},\quad 0\le s_i<3n,
$$
where the offsets list the nonzero $e_{n+s_i}$. A solution has
$b=M_{4n}$, $c_i=-e_{n+s_i}$. In particular $b$ is odd and
$|b|\le2^{4n-1}$. There must be a nonzero carry since $3^3>2^4$.

Use coordinates $(b,w_i c_i)$ with scales $(2^{4n},w_i)$.
The scaled lattice has determinant $2^{\rho n}$ where
$\rho=3\log 3-4\in(.7,.8)$. The minimum-product bounds of (3)
therefore hold with $\rho$ in place of $.39$, and
$1\le\lambda_1\le2$. The first logarithmic gap of at least
$\gamma n$ exists since $d+d^2\gamma n<\rho n-\log(d!)$
for $n\ge n_0$. At that gap $\lambda_k\le2^{1+d\gamma n}$
and the short span contains the given solution since
$2<2^{\gamma n}$. Tail independence follows by the same cofactor
argument since
$$
 l!2^{4n+l(1+d\gamma n)}<3^{3n}\quad (l\le d).
$$

Use the row construction (5) and parametrization (6) there.
Use ordinary rows at 2 and replace row 1 by the sum at 3.
The finite weights at 2 are $0,-(n+s_i)/n$, and at 3 they are
$-3\log3,-(3n-1-s_i)\log(3)/n$. At infinity use the logarithms
of the new row scales and minima as before. The total of all weights
is at most zero, by the upper minimum-product bound. Absolute
weights are at most 8 since $w_i\le2^n3^{3n}$ and
$\lambda_d\le2^{\rho n}$. The distinguished minor saving (7)
is unchanged. In the polynomial construction use $[-9,9]$ in
Hoeffding's bound, giving $\exp(-m_0\epsilon^2/162)<1/100$,
where $m_0=B^{26}$ is the number of scales in that argument.
All basis and coefficient counts are unchanged.

For the line choice in Section 4 there, retain $a_i=f([e_i,Y'])$
with $e_i$ here denoting coordinate vectors, and require $a_1\ne0$
as before. Divide the vector $(a_i)$ by its integer gcd, writing
the result as $(a'_i)$. The relation with the given lattice solution
implies
$$
 M_{4n}a'_1+\sum_i w_i c_i a'_{i+1}=0,
 \qquad 2^n\mid a'_1.
$$
Some $a'_i$ is odd. Varying the corresponding entry of $v$
in $\{1,\ldots,G\}$ excludes at most one value to ensure
$G\nmid \sum_i a'_i v_i$ if $G$ is a power of two. For arbitrary
$G=B^{14}$ use the modulus $2^{\lceil\log G\rceil}$ instead,
also excluding at most one value. The ratio
$-\sum_i a'_i v_i/a'_1$ then has reduced denominator at least
$2^n/(2G)\ge2^{n/2}$. This gives the required projective height on
more than half the grid. All interpolation, binary form nonvanishing
and parameter-grid steps apply with unchanged bounds, since these
use the projective height only. Removing a differentiated entry
now costs at most $9n$ including loss of the minor saving. The
constant 63 in the final contradiction is replaced by
$3+3\cdot9\cdot5=138$, still below $B^3/8$. Counting powers of
four in each scale interval costs no more than counting powers of
two, proving (2).

Let $H$ be the path length after the initial zero, $t=\lfloor\log H\rfloor$.
Then the number of $1\le i\le H$ with $|r_i|\ge1/5$ is at least
$$
 g(t)=\max(1,2^{-180}t^{33/32}). \tag{3}
$$
Indeed the first index counts. For $t<2^{168}$ this suffices.
Otherwise put $J=\lfloor t/2\rfloor$ and
$B=\lfloor(J/2)^{1/32}\rfloor\ge32$. At least $J/2$ of the $J$
complete scales have at least $B$ nonzero carries. Each such carry
forces at least one of its two endpoint magnitudes to be at least
$1/5$ by integrality, and each index covers at most two carries.
Thus the count is at least $JB/4$, which implies (3) by $J\ge t/3$
and $B\ge t^{1/32}/4$.

## 2. Counting all paths of a given cost

Let the cost $K$ count indices $i=1,\ldots,H$ with $|r_i|\ge1/10$.
The number of paths of cost $K$ over **all** lengths is at most
$$
 2^{2^{190} K}. \tag{4}
$$
For this purpose allow arbitrary starting values when considering
subintervals. Two continuations from the same value first differing
at the next step have centered difference $-1/2$ there. Their
centered differences obey the same integer recurrence modulo one.
Hence two such continuations of length $l$ have combined cost at
least $g(\lfloor\log l\rfloor)$ by (3) and the circle triangle
inequality.

Here is an encoding that accounts for possible late divergence.
On a block of length $l\ge2$ call the block light if its cost is
strictly less than $g(\lfloor\log l\rfloor-1)/2$. For any given
starting value **the first $\lfloor l/2\rfloor$ steps** of all
light blocks are identical. Otherwise from the first difference
there are at least $l/2$ steps including the differing one, in
contradiction to the combined cost bound. The entire light block
need not be unique.

For fixed $H$, partition from the left by taking the largest power
of two $l$ with $2l$ at most the remaining length, until one final
step is left. At most two initial blocks of each size occur, since
the remaining length at the first choice of $l$ is less than $4l$.
Each block of length $l$ has at least $l$ subsequent steps.
Write one bit recording whether the doubled block is light.
If so its first $l$ steps are known and need no more bits.
Otherwise bisect the original block and encode its halves in order,
with their own lookahead. At length one simply record the choice
of successor using one bit (there are two), also doing this for
the final leftover step. This code is decodable given $H$ by
testing the two possible successors recursively for existence of
a light extension, without any efficiency requirement.

At any fixed length $2^j$ the blocks tested are disjoint before
extension. Their doubled versions overlap with multiplicity at most
two. Thus there are at most $4K/g(j)$ bisections of this size.
Since
$$
 \sum_{j\ge0}1/g(j)\le1+2^{180}(1+32),
$$
by integral comparison, the number of bisections is at most
$2^{188}K$. By (3), $t\le 2^{180}K$, so at most
$2(t+1)+1$ initial blocks including the leftover are needed.
Each bisection adds two nodes, with one bit per node. There are
less than $2^{2^{180}K+1}$ lengths to consider and fewer than
$2^{2^{189}K+1}$ binary strings per length. This proves (4).

## 3. Fourier summation

For $h\ne0$ modulo $2^L$, take $H=L-v_2(h)$ and center
$$
 r_j=h2^{H-j}3^{-H+j-2}/2^L\pmod1\qquad(1\le j\le H),
$$
using modular inverses as in FirstPassageFourier. This is exactly
a path of Section 1. For fixed $L,H$ it determines $h$ by $r_H$.
The adjacent swap at $i=H-j$ has phase difference $r_j$.

Assume $H\ge72$. Among the $K$ costly steps, at most six are
excluded by $6\le j\le H-1$. Greedy selection in increasing order
retains at least $(K-6)/6$ indices at mutual distances at least six
when $K>6$. There is at least one available index even when $K\le6$:
otherwise all $6\le j\le17$ have magnitude below $1/10$, and
$|r_{17}|\ge2^{-6}(3/2)^{11}>1/10$ by exact growth, impossible.
Cap the selection at $\lfloor m/12\rfloor$. Since
$m\ge L/6\ge H/6$, this cap is at least $H/144$.
Hence at least $K/144$ indices are retained (for $K\le12$
one suffices).

Use the six-letter swaps of FirstPassageFourier. On each occurrence
the cosine factor is at most $63/64$, since for
$1/10\le x\le1/2$,
$1-\cos(\pi x)=2\sin^2(\pi x/2)\ge 2x^2$.
In the deletion and insertion calculation there replace $7/8$
by $63/64$ and $c=1/4$ by $2(1-63/64)=1/32$.
The identity $sG=m B_t+2ctB_{t-1}(m-2)$ and nonnegativity
still apply. The probability of either pattern in the unconstrained
exposure is at least $m^2/(32L^2)\ge1/1152$ at every mark.
It follows that
$$
 |A(h)|\le\exp(-K/(144\cdot64\cdot1152))\le\exp(-2^{-24}K).
$$
By (4) the contribution to (1) is bounded by
$\sum_{K\ge1}2^{2^{190}K}\exp(-2^{206}K)<2^{-102}$.

For $1\le H<72$, use the initial alternatives 100 and 010.
Both preserve the slot count and stay positive as $s\ge2$.
Their combined probability, writing $F_m=s\binom Lm/L$, is
$$
 2F_{m-1}/F_m=
 \frac{2m(L-m)(L-m-1)}{(L-1)(L-2)(L-3)}\ge1/12
$$
using $m\ge L/6$, $L\ge5$ and $L-m\ge2L/3$.
The phase separation has circle distance at least $2^{-71}$,
so $|A(h)|\le 1-2^{-146}$ by the same cosine estimate.
There are fewer than $2^{72}$ such frequencies.
Their contribution is below $2^{-102}$, proving (1).

## 4. The initial seed

For $s=1$, $m\ge2$ the first bit is forced to be 1.
The remaining word has $s'=3$, $m'=m-1$ and $s'\le3m'$.
For a perturbation of the shifted seed to $7+z$, the residue
of $z$ giving the word is $-7-X$ by the orbit recurrence.
Writing $X'$ for the shortened sum, this gives
$$
 z\equiv-7-1/3-(2/3)X'\pmod{2^L}.
$$
All such $z$ are even. Their halves modulo $2^{L-1}$ are odd
affine transforms of $X'$, since $(-7-1/3)/2=-11/3$.
Thus the sum of $P$ independent uniform first-failure perturbations
has probability $(1\pm2^{-100})2^{1-L}$ of being zero.

This statement is about a sum of independent perturbations. It
does not decide whether a single one can equal zero. Indeed translation
by an even residue preserves the magnitude estimates and can change
membership of zero in the original set.
