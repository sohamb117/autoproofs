# Norms and the terminal cofactor

Use a hypothetical first failure $F=3K+1$ from 8 and write
$y_i=a_i-1$, $u_i=y_i\bmod2$. Put
$$
 N=1+\max\{i<F:u_i=1\},\quad v=v_2(y_F),\quad h=F+1+v,
 \qquad C=\frac{y_F}{2^v3^{F-N}} .
$$
The exact check through 156000 gives $N\ge K\ge52000$.
We have $F-N\ge3$ by nonnegative credit at $F-3$.
The last $F-N$ steps multiply $y$ by $3/2$. Also
$2y_N=3y_{N-1}+1$, so $C$ is an integer prime to 6. With $t=2/3$
and $\beta=3/2$,
$$
 1\le C<8\beta^N/2^{F-N+v}<2^N,\qquad h<4+N\log_2 3<2N .
$$
These inequalities use $y_F<8\beta^F$.

**Claim.** One can construct a monic irreducible $P$ of degree $N$
over the integers with constant term 2, coefficient magnitudes at
most 19 and
$$
             3^N P(t)=2^h C.                                     \tag{1}
$$
For a root $\alpha$, the order $\mathcal O=\mathbb Z[\alpha]$
contains
$$
       \eta=\frac{2-3\alpha}{\alpha^h},\qquad
       \mathrm{Norm}(\eta)=(-1)^{Nh}C,\qquad
       [\mathbb Q(\eta):\mathbb Q]=N.                              \tag{2}
$$
Here the norm is from $\mathbb Q(\alpha)$ to $\mathbb Q$.
Moreover, for every positive divisor $b$ of $C$ the construction
can choose $P$ and a sign $q\in\{b,-b\}$ such that
$$
  \eta-q\in\alpha^N\mathcal O,\qquad
  0<2^{h+N} b\le
   |\operatorname{Res}(P,2-3X-qX^h)|,                             \tag{3}
$$
with divisibility by the displayed lower bound.

## Constructing the polynomials

Take $H$ over $\mathbb F_2$ monic irreducible of degree $N-1$
such that a root $\theta$ has order $2^{N-1}-1$.
Such a polynomial can be found by enumerating the monic polynomials
of that degree and testing in their residue rings. Indeed the roots
of $X^{2^{N-1}}-X$ in a splitting field form a field of
$2^{N-1}$ elements, by separability and the Frobenius identity.
Its multiplicative group is cyclic, since in a finite abelian group
there is an element of order the exponent (combine maximal prime
power orders), and a polynomial $X^a-1$ has at most $a$ roots.
A generator thus lies in no proper subfield. Its minimal polynomial
has the required degree and $H(0)=1$.

Set
$$
 W=14+\sum_{i<F} u_i X^{i+1},\qquad
 R=6+\sum_{j=1}^{N-2}(\epsilon_j+2\delta_j)X^j,\qquad
 P=W+(3X-2)R .
$$
Choose bits $\epsilon_j$ so that $P\bmod2=XH$, which is possible
and unique since $W$ is monic with $[X]W=1$ and the free coefficients
affect positions 2 through $N-1$ independently. The bits $\delta_j$
are free. The coefficient bounds follow by multiplication.
The seed recurrence $2y_{i+1}=3y_i+u_i$ gives $W(t)=2t^F y_F$,
which proves (1).

Any proper factorization over the rationals would yield a monic
integer factor reducing to $X$ and another reducing to $H$, since
the leading coefficient is one. The linear factor would have an
even integer root dividing 2, hence $\pm2$. The factor reducing to
$H$ has odd constant term, so its value at $t$ has valuation zero
at two. But $v_2(t-2)=2$ and $v_2(t+2)=3$, both smaller than $h$.
This proves irreducibility for every choice of the free bits.

## The order and the norm

For $1\le j\le h$ the map $\mathcal O\to\mathbb Z/2^j\mathbb Z$
given by $\alpha\mapsto t$ is well-defined by (1) and surjective.
The kernel contains $\alpha^j\mathcal O$, which already has index
$2^j$ by the determinant of multiplication, since
$\mathrm{Norm}(\alpha)=(-1)^N2$.
Consequently $2-3\alpha$ belongs to $\alpha^h\mathcal O$,
and the norm in (2) follows by (1) and
$\mathrm{Norm}(2-3\alpha)=3^N P(t)$.

The image of $\eta$ under reduction modulo two followed by
$\alpha\mapsto\theta$ equals $\theta^{1-h}$. It has order at least
$(2^{N-1}-1)/(h-1)>2^{(N-1)/2}$ since $h<2N$ and $N\ge52000$.
A proper subfield has size at most $2^{(N-1)/2}$ by the tower
law. Hence this image has degree $N-1$ over $\mathbb F_2$.
Under the other reduction $\alpha\mapsto0$, the image of $\eta$
is 1 because its norm is odd. The minimal polynomial of $\eta$,
monic integral since $\eta\in\mathcal O$, must reduce to a
multiple of two distinct monic irreducibles of degrees $N-1$
and 1. This proves the degree in (2).

## Prescribing a residue of the norm generator

Write $\rho$ for evaluation at $t$ modulo $2^N$. We have
$$
       \rho(\eta)P'(t)\equiv 3^{h+1-N} C\pmod{2^N}.               \tag{4}
$$
To see this, let $G(X)=(P(X)-P(t))/(X-t)$, with coefficients
in $\mathbb Z[1/3]$. Then
$\eta G(\alpha)=3^{1-N}C(2/\alpha)^h$.
Here $2/\alpha=3+\alpha^{h-1}\eta$, which maps to 3 since
$h-1\ge N$. Applying $\rho$, allowing denominators prime to two,
gives (4).

The value $P'(t)=W'(t)+3R(t)$ is odd. Two choices whose first
differing bit is $\delta_j$ give derivative values differing by
an element of valuation $j+1$, since the later terms have strictly
larger valuation. Thus as the bits vary, the derivatives cover
exactly one odd residue class modulo 4 among residues modulo $2^N$.
The same holds for $\rho(\eta)$ by (4), with a possibly different
class. For each odd $b$ exactly one of $\pm b$ has the right residue
modulo 4. The bits can be chosen in increasing order to obtain
$\rho(\eta)=q\bmod 2^N$, by fixing $P'(t)$ successively
modulo $2^{j+2}$ according to (4).

This proves the ideal membership in (3). Also evaluation
$\alpha\mapsto t$ modulo $b$ is well-defined by (1) for $b\mid C$.
For $b>1$ it sends $\eta$ to zero, since $t$ is invertible there.
The Chinese remainder theorem gives a surjection
$\mathcal O\to\mathbb Z/(2^N b)\mathbb Z$ annihilating $\eta-q$.
Since $\eta$ has degree $N$, the element $\eta-q$ is nonzero.
Its absolute norm is thus a positive multiple of $2^N b$.
Finally $2-3\alpha-q\alpha^h=\alpha^h(\eta-q)$, so the absolute
resultant is $2^h$ times that norm, proving (3).


## Exact valuation and an archimedean constraint

For any of the polynomials constructed above and any odd integer $q$,
the contribution at two to the resultant has an exact form.
Let $a\in 2\mathbb Z_2$ be the unique even root of $P$.
This root lifts the simple root zero modulo 2. Write
$U=(2-3a)/a^h$. Then
$$
 v_2(\operatorname{Res}(P,2-3X-qX^h))=h+v_2(U-q).             \tag{5}
$$
Indeed over $\mathbb Z_2$ divide $P$ by $X-a$. The quotient is
monic and reduces to $H$. The second polynomial reduces to
$X(1+X^{h-1})$, coprime to $H$ by the order of $\theta$.
Thus the quotient contributes an odd resultant. In the linear factor
$a$ has valuation one by the constant term of $P$, giving (5).
In particular the construction with $q=\pm1$ places the entire
exponent at a single root.

For this choice let $\alpha_i$ list the complex roots of $P$ and put
$M=\prod_i\max(1,|\alpha_i|)$. Then
$$
 (h+N)\ln2\le
 h\ln M + \sum_i\ln(1+|2-3\alpha_i|),
 \qquad
 M^2\le 14^2+K+\| (3X-2)R\|_2^2+
       2\sum_{i<F}u_i [X^{i+1}]((3X-2)R)-336.                  \tag{6}
$$
Here $\|\cdot\|_2$ is the Euclidean norm of the coefficients.
For the first inequality bound each resultant factor by
$\max(1,|\alpha_i|)^h(1+|2-3\alpha_i|)$ and use (3).
The second follows by the circle mean estimate from HeightFactor.md,
expanding $\|W+(3X-2)R\|_2^2$ and using $R(0)=6$.
