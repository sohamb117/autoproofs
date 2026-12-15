# A polynomial bound on the number of sparse dyadic scales for seed eight

All logarithms in this note are to base two. Write $y_i=a_i-1$,
$u_i=y_i\bmod2$, so $y_0=7$ and
$2y_{i+1}=3y_i+u_i$. Continue the integers irrespective of the credit.
Put $E(N)=\sum_{i<N}u_i$.

**Theorem.** For every integer $D\ge32$,
$$
 \#\{j\ge0:E(2^{j+1})-E(2^j)\le D-1\}\le D^{32}. \tag{1}
$$
In particular, if $J\ge 2D^{32}$ then $E(2^J)\ge DJ/2$.
Choosing $J=\lfloor\log N\rfloor$ and
$D=\lfloor(J/2)^{1/32}\rfloor$ when this is at least 32 yields
$E(N)\gg(\log N)^{1+1/32}$.
The count does not bound the location of the last exception.

The main device is to use matrices of size $d\times(d-k)$ in
place of coordinates on a full exterior power. A distinguished
minor is small on an incidence hypersurface. We build the auxiliary
polynomial in the entries of the matrices, gaining a power of the
minor on average. Nonvanishing on the hypersurfaces is reduced to
a binary form argument using one varying column.

We use [Evertse and Ferretti, *A further improvement of the
Quantitative Subspace Theorem*, Proposition 12.1](https://arxiv.org/pdf/1008.2340)
as stated on page 49. Our use of block-dependent weights is inspired
by [Stephan, §3.1](https://arxiv.org/pdf/2611.16536).
The constructions and estimates for the matrix version are given
below.

## 1. Lattice data for a scale

Use the parameters
$$
 \gamma=D^{-4},\quad \epsilon=D^{-10},\quad G=D^{14},
 \quad m=D^{26},\quad A=D^{70},\quad n_0=A^{10m}.
$$
Take $n=2^j\ge n_0$ counted in (1). List the offsets where
$u_{n+s}=1$ as $0\le s_1<\cdots<s_{d-1}<n$.
Multiplying the iterated recurrence by three gives a solution
$b=3y_n$, $c_i=1$ to
$$
 3^nb+\sum_{i=1}^{d-1}w_i c_i\equiv0\pmod{2^n},
 \qquad w_i=2^{s_i}3^{n-s_i}. \tag{2}
$$
Here $7(3/2)^n\le y_n\le8(3/2)^n$ by geometric summation, so
$2^{.58n}\le b\le2^{.61n}$ using
$.58<\log(3/2)<.60$ (raise to power 50). Thus $2\le d\le D$,
since a zero tail would force $2^n\mid b$.

Use the lattice of all solutions of (2) in coordinates
$x=(3^nb,w_1c_1,\ldots,w_{d-1}c_{d-1})$ with coordinate scales
$B=(3^n2^{.61n},w_1,\ldots,w_{d-1})$ and norm $\max_i |x_i|/B_i$.
The scaled lattice has determinant $2^{.39n}$ since (2) has index
$2^n$ by oddness of $3^n$. For its successive minima,
$$
 1=\lambda_1\le\cdots\le\lambda_d,\qquad
 2^{.39n}/d!\le\prod_i\lambda_i\le2^{.39n}. \tag{3}
$$
The first equality uses the seed solution and integrality of the
tail, with $2^n\mid b$ for zero tail. The lower product bound follows
by expanding the determinant of independent minimum vectors.
For the upper bound use Minkowski's second theorem
$\mathrm{vol}(K)\prod\lambda_i\le2^d\det\Lambda$
for a full lattice and origin-symmetric convex body with interior,
here the unit cube of volume $2^d$ in the scaled coordinates.

There is an index $1\le k<d$ with
$$
 \lambda_k\le 2^{d\gamma n},\qquad
 \lambda_k/\lambda_{k+1}\le2^{-\gamma n}. \tag{4}
$$
Indeed take the first gap of at least $\gamma n$ in the logarithms.
If none exists the log product is at most $d^2\gamma n$,
contradicting (3). Let $T$ be the rational span in $x$ coordinates
of the first $k$ independent minimum vectors. It contains the seed
solution $x^*$ by the strict gap. Its projection to the last $d-1$
coordinates has rank $k$. Otherwise a minimal dependent set of
$l$ tail columns (write the vectors as columns and remove row 1,
then divide tail rows by $w_i$) has rank $l-1$. Its signed minors
on $l-1$ independent rows give a nonzero integer combination
with zero tail and $0<|b|\le l!2^{(.61+ld\gamma)n}<2^n$,
impossible. The empty minor is 1.

## 2. Row bounds and the distinguished minor

There is a row permutation $\pi$ and a list of independent lattice
vectors $z_j$ preserving all initial spans of the minimum vectors,
such that
$$
 |(z_j)_{\pi(i)}|\le B_{\pi(i)}2^{2d}\min(\lambda_i,\lambda_j).
 \tag{5}
$$
Divide rows by their scales. Starting from independent minimum vectors
$g_j$, use real column elimination. At step $j$ subtract multiples
of earlier reduced columns to zero their pivot rows in order, then
take a largest absolute entry as the new pivot. Each subtraction
at most doubles the sup norm, so the reduced columns $f_j$ have
norm at most $2^{j-1}\lambda_j$. In the expansion of $g_j$
as $f_j$ plus earlier $f_i$, add integer multiples of
$g_{j-1},\ldots,g_1$ in that order to bring all earlier coefficients
into $[-1/2,1/2]$, by triangularity. This preserves lattice membership
and initial spans. Row $\pi(i)$ sees terms only up to $\min(i,j)$.
Restoring scales gives (5).

Put $a=d-k$, $L=da$. A matrix $X$ of $a$ columns lies on the
hypersurface of interest when
$$
 f(X)=\det[z_1,\ldots,z_k,X]=0.
$$
Write $Z=[z_1,\ldots,z_d]$. We will evaluate at integral matrices
$$
 X=Z\begin{bmatrix} U\\ VW\end{bmatrix}, \tag{6}
$$
where $U,V,W$ have sizes $k\times a,a\times(a-1),(a-1)\times a$
and entries in $\{1,\ldots,G\}$. For $a=1$ the bottom block is
zero. Over the rationals and without the entry restrictions this
parametrizes every matrix on $f=0$, by rank factorization.

At infinity and 3 use the ordinary rows. At 2 replace row 1 by
the sum of all rows, retaining the others. Denote the row operations
by $L_v$, using $|p|_p=1/p$. Use the following row weights:
$$
 b_{\infty,\pi(i)}=(\log B_{\pi(i)}+\log\lambda_i)/n,
 \quad b_2=(-1,-s_1/n,\ldots,-s_{d-1}/n),
 \quad b_3=(-\log3,-(1-s_1/n)\log3,\ldots,-(1-s_{d-1}/n)\log3).
$$
They have absolute value at most 3 and
$\sum_{v,i} b_{v,i}\le0$ by (3). For all entries of $L_v X$,
$$
 |(L_vX)_{ij}|_v\le C_v2^{n b_{v,i}},
 \qquad C_2=C_3=1,\quad C_\infty=2^{D^3}.
$$
This follows at finite places by (2) and integrality, and at infinity
by (5), since the combination coefficients are bounded by $dG^2$.

Write $I=(\pi(k+1),\ldots,\pi(d))$ in this order and
$\Delta(X)=\det X_I$. Then
$$
 |\Delta(X)|\le 2^{D^5}2^{n(\sum_{i\in I} b_{\infty,i}-\gamma)}.
 \tag{7}
$$
Indeed expand by Cauchy–Binet. The term using just the last $a$
columns of $Z$ vanishes since $VW$ has rank below $a$. Every
remaining determinant term uses a column of index at most $k$,
so (5) and (4) save $2^{-\gamma n}$ on that column. The factor
$2^d(a!)^2(dG^2)^a 2^{2da}$ is at most $2^{D^5}$.

## 3. An auxiliary polynomial in matrix entries

Suppose there are $m$ such scales $n_h$ with the same pair $(d,k)$,
$n_1\ge n_0$ and $n_{h+1}\ge A n_h$. Attach the index $h$ to
their data. Set $F=D^6 n_m$, $r_h=F/n_h$, $S=\sum_h r_h\le2r_1$.
All degrees are positive integers as the scales are powers of two.
Use one block of $L$ variables per matrix with homogeneous degree
$r_h$ in that block. Let $\mu_{hv}=d^{-1}\sum_i b_{hv,i}$.

For the finite places use the monomial basis in the entries of
$L_v X_h$. At infinity modify the ordinary monomial basis as follows.
For each monomial replace the largest possible power of the diagonal
product on $I_h$ by that power of $\Delta_h$. Write $q_h$ for its
exponent, the minimum of the $a$ corresponding diagonal exponents.
This gives a basis: every other term of the determinant has smaller
sum of diagonal exponents and all row degrees are unchanged.
In all bases write $e_{hi}$ for the degree in row $i$ of block $h$,
including determinant factors. Call a basis element bad at $v$ when
$$
 \sum_h\frac{\sum_i b_{hv,i}e_{hi}
 -\mathbf1_{v=\infty}\gamma q_h}{r_h}>
 \sum_h\mu_{hv}-\mathbf1_{v=\infty}\frac{m\gamma}{8D^3}+m\epsilon .
 \tag{8}
$$

Under the uniform choice of basis element the blocks are independent
and the ordinary indexing monomial is uniform in each block. The
expected row degree is $r_h/d$. For $t=\lfloor r_h/(2aL)\rfloor$,
$$
 \Pr(q_h\ge t)=
 \frac{\binom{r_h-at+L-1}{L-1}}{\binom{r_h+L-1}{L-1}}
 =\prod_{j=1}^{L-1}\left(1-\frac{at}{r_h+j}\right)\ge1/2 .
$$
Since $r_h\ge D^6$, we get
$\mathbb E(q_h/r_h)\ge1/(8aL)\ge1/(8D^3)$.
Each summand on the left of (8) lies in $[-4,4]$.
Hoeffding's upper tail bound for independent real random variables
in intervals of lengths $l_i$ at distance $u>0$ above the expected sum
is $\exp(-2u^2/\sum l_i^2)$. Applied with $l_i=8$ and $u=m\epsilon$,
it gives a bad fraction at most $\exp(-m\epsilon^2/32)<1/100$.

We may therefore choose an integral nonzero polynomial $P$ with these
multidegrees and no bad terms in any of the three bases. Here are
explicit coefficient bounds. Conversion of an ordinary monomial to
the finite bases costs at most $d^S$ in coefficient absolute sum.
For the infinite basis, replace one diagonal product by the determinant
minus all other signed products, retaining extracted determinants
as formal factors. Each step decreases the remaining ordinary
diagonal degree by at least one on each branch and branches into
at most $a!$ terms. Conversion costs at most $(a!)^S$. There are
$V_0\le L^S$ monomials (words of length $r_h$ on $L$ letters
surject onto block monomials). Impose the fewer than $V_0/10$ bad
coefficient equations on integer vectors in $[0,2^{D^4S}]^{V_0}$.
Each equation takes at most $2^{3D^4S}$ values, so two vectors
agree on all equations. Their difference gives $P$. In every basis
its coefficient absolute sum is at most $2^{2D^4 S}$.

## 4. Nonvanishing on small integral matrices

A derivative below is factorial-normalized, i.e. a Taylor coefficient
under translation. Its cost is $\sum_h l_h/r_h$ for block orders
$l_h$. We prove that some derivative of $P$ of cost at most
$5m\epsilon$ is nonzero at a tuple of matrices of type (6).

We use the elementary multiplicity bound: for a nonzero polynomial
of total degree $r$ in $l\ge1$ variables the sum of the orders of
vanishing on a product of $l$ copies of a set of $G$ distinct
rationals is at most $rG^{l-1}$. For $l=1$ this is the root count
with multiplicity. For induction write the polynomial with leading
coefficient $Q$ in the last variable of degree $s$ in that variable.
At a fixed base point differentiate in the base variables with order
equal to the vanishing order of $Q$ there so that the result has
degree $s$ in the last variable. The original orders over this
fiber sum to at most $G$ times that base order plus $s$. Apply
induction to $Q$, whose degree is at most $r-s$.
When other blocks remain free, apply this to any one nonzero
coefficient polynomial in the current block. A choice preserving
that coefficient after differentiation keeps the whole polynomial
nonzero in the remaining blocks.

### Choosing lines

For each scale choose a matrix $Y=[v,Y']$ with entries in
$\{1,\ldots,G\}$. We want the point on the line of matrices
$$
 X(s,t)=[s e_1+t v,\ tY']
$$
given by $(s,t)=(-f(Y),f([e_1,Y']))$ to be a nonzero rational pair
of large projective height. Here $e_i$ denotes a coordinate vector.
Put $a_i=f([e_i,Y'])$ for this paragraph. Tail independence gives
that $a_1$ is a nonzero polynomial in $Y'$: extend the $k$ independent
projected columns to a basis of the tail space. Thus the fraction
of $Y'$ with $a_1=0$ is at most $(a-1)/G$ by the multiplicity bound
(and zero when $a=1$). For all other choices,
$$
 0=\sum_i x^*_i a_i,\qquad
 \max_i |a_i|\ge 2^{.58n}|a_1|/d,
$$
using $x^*\in T$, $x^*_1=3^n(3y_n)$ and $|x^*_i|\le3^n$
for $i>1$. Vary the component of $v$ attaining that maximum,
holding the rest fixed. At most one choice gives
$|f(Y)|<\max_i|a_i|/3$. Thus more than half of the full matrix
grid gives a pair with $t\ne0$ and $|s/t|\ge2^{n/2}$.
At this pair $f(X(s,t))=0$ by multilinearity.

Apply the multiplicity bound successively to the blocks of $P$.
In each choose a good $Y_h$ and a derivative of order at most
$2r_h/G$ preserving a nonzero polynomial after this specialization.
Consequently a single mixed derivative $P_0$ of cost at most
$2m/G$ is nonzero at the chosen tuple $Y_h$. Substitute the lines
into $P_0$. The result $P_1$ is nonzero by evaluating at all
$(0,1)$. It is homogeneous in each pair of degree
$r'_h\in[(1-2/G)r_h,r_h]$. Its primitive Euclidean coefficient
height satisfies $H_2(P_1)\le2^{D^6 S}$ by the ordinary coefficient
bound, derivative binomial factors at most $2^S$ and line
substitution cost at most $(G+1)^S$.

### Binary form step

Use Proposition 12.1 of Evertse–Ferretti with $m$ blocks,
dimension $2$, parameter $\epsilon\in(0,1]$ and degrees $r'_h$.
Both dimensions are at least two, the degrees are positive integers,
and the required ratio condition follows from
$r'_h/r'_{h+1}\ge A/2\ge 2m^2/\epsilon$. Take for each hyperplane
the rational line in two dimensions spanned by the integral pair
just constructed. Its Euclidean projective height $H_2$ (norm of
a primitive integer generator) is at least $2^{n_h/2}$ by the
absolute ratio. The height condition is
$$
 H_2(\text{line}_h)^{r'_h}
 \ge (e^{\sum_j r'_j} H_2(P_1))^{(3m^2/\epsilon)^m}.
$$
The left logarithm is at least $F/4$. The right logarithm is at most
$(2+D^6)2r_1(3D^{62})^m<F/4$ by $n_1\ge D^{700m}$.
Use the grids of integer multiples of the generators with multipliers
of absolute value at most $2/\epsilon$ as prescribed there.
The proposition gives nonzero points on these lines and a nonzero
derivative value of $P_1$ at those points with orders $l_h$ satisfying
$\sum l_h/r'_h\le2m\epsilon$. As the substitutions are linear,
some derivative of $P_0$ of those block orders is nonzero at the
resulting rational matrices on the hypersurfaces. This follows
also by expanding in the two increments in each block. Combining
derivatives only introduces nonzero binomial factors. Thus a derivative
$P_2$ of $P$ of cost at most $2m/G+2m\epsilon$ restricts to a
nonzero polynomial under the parametrizations (6) with free variables.

### Returning to bounded entries

That polynomial in the parameters has degree at most $2r_h$ in
each block. Use the multiplicity bound successively on the full
parameter grids to get a nonzero derivative there of additional
cost at most $2m/G$. In Taylor expansion every increment of a
matrix entry has zero constant term in the parameter increments.
Thus some derivative in the original entries of $P_2$ of no larger
block orders is nonzero at these integral matrices. This proves the
assertion with total cost at most $5m\epsilon$.

## 5. Product contradiction and counting

Call the resulting nonzero integer Taylor coefficient $z$.
At each place expand $P$ in its good basis and evaluate the
coefficient by translation at the chosen matrices. At finite places
each differentiated entry costs at most $3n_h$ in the logarithm
of the bound because the row changes are integral and the weights
are at least $-3$. All coefficients are integral in these bases.
At infinity use (7) on every undifferentiated determinant. For a
determinant with one or more differentiated entries, expand in
permutations and use the ordinary row bounds. This loses the
$\gamma n_h$ saving at most once per differentiated entry in
addition to the row weight removed. Across the whole expansion
all constant factors at infinity cost at most $D^7 S$ in the
logarithm: the coefficient sum costs $2D^4 S$, determinant
expansions at most $S\log(d!)$, choices of differentiated factors
at most $S$, and row and minor constants at most $(D^3+D^5)S$.

Consequently (8) with the good inequality and $n_hr_h=F$ give
$$
 \log |z|_v\le
 F\left(\sum_h\mu_{hv}
 -\mathbf1_{v=\infty}\frac{m\gamma}{8D^3}
 +m\epsilon+4\sum_h l_h/r_h\right)
 +\mathbf1_{v=\infty}D^7 S
$$
where $l_h$ now denotes the final block orders.
On summing over the three places, $\sum_v\mu_{hv}\le0$,
so the total is at most
$$
 Fm\left(-\frac1{8D^7}+63D^{-10}\right)+D^7 S<0
$$
since $S\le2F/n_1$ and $D\ge32$. But every nonzero integer
satisfies $|z|\,|z|_2\,|z|_3\ge1$. This excludes the separated
scales in Section 3.

For each of at most $D^2$ pairs $(d,k)$, greedily take the smallest
remaining scale $n$ and discard all those in $[n,An)$.
Fewer than $m$ choices are possible and each accounts for at most
$1+\log A$ dyadic scales. Including the ones below $n_0$, we get
at most $1+10m\log A+D^2m(1+\log A)<D^{32}$ as claimed.

This result concerns the number of sparse scales. Its lower bound
on $E(N)$ does not give the linear inequality $3E(N)\ge N$.
