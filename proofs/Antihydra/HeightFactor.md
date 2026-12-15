# A large irreducible factor forced by each next even step

Write $y_i=a_i-1$, $u_i=y_i\bmod2$, $t=2/3$, $\beta=3/2$.
For $n\ge1$ put
$$
 W_n(X)=14+\sum_{0\le i<n} u_i X^{i+1},
 \qquad E(n)=\sum_{i<n}u_i.
$$
For the next even time $s\ge n$ define $L=s+1$. This time exists and
$s=n+v_2(y_n)$, since until an even step of $a$ the positive integer
$y$ is multiplied by $3/2$. We include $s=n$ when $u_n=1$.

There is a unique monic irreducible factor $A$ over the rationals of
$W_n$ with even constant term. It occurs once. If $d=\deg A$, then
$$
    |3^d A(t)|=2^L v,\qquad
    v\ \text{a positive divisor of } y_n/2^{s-n},\qquad 3\nmid v.
                                                                    \tag{1}
$$
For every integer $m\ge1$ the following effective inequality holds:
$$
   (2^L v)^{2m}\le
   3^{2dm+m(m+1)} (d+m)^d (196+E(n))^{d+m-1}.                      \tag{2}
$$
In particular
$$
               d>.6214L\qquad(L\ge156000).                       \tag{3}
$$
For a first failure $F=3K+1$, take $n=F$. Then $E(n)=K$,
$L=F+1+v_2(y_F)$ and $F>156000$ by the direct computation
in check_cyclic_height.py. If $i$ is the last even time below $F$,
$d\le i+1$ and
$$
    v\ \mid\ (3y_i+1)/2^{s-i}.
$$
One can also apply (2) to every pair of consecutive even times
$i<s<F$ with $n=i+1$. The factors singled out by (1) for distinct
next even times are distinct as their evaluations have different
2-adic valuations.

## The two valuations

Iteration gives $W_n(t)=2y_n t^n$. The polynomial $W_n$ is monic,
since $u_0=1$ and each nonzero coefficient of positive index is one.
Its monic irreducible factors have integer coefficients by Gauss's
lemma. Their constant terms multiply to 14, so exactly one counted
with multiplicity is even. For every monic factor $B$ of degree $b$,
the integer $3^b B(t)$ is $B(0)$ modulo two and $2^b$ modulo three.
Thus the entire 2-adic valuation of $3^{\deg W_n}W_n(t)$ lies in
$3^d A(t)$. It is $n+1+v_2(y_n)=L$. The odd part divides the odd
part of $y_n$, giving (1). In the application to the last even time
$i$, $y_n=3^{n-i-1}(3y_i+1)/2^{n-i}$ and $v$ is prime to three.
This proves the additional divisibility.

## The determinant estimate

Let $\alpha_1,\ldots,\alpha_d$ be the distinct roots of $A$. Put
$M(A)=\prod_j\max(1,|\alpha_j|)$. The usual Mahler measure estimate
gives
$$
             M(A)\le M(W_n)\le (196+E(n))^{1/2}.
$$
Indeed all factors are monic, so the first inequality follows by
multiplication over the roots. For the second, the circle mean of
$\log |e^{i\theta}-z|$ equals $\log\max(1,|z|)$, by the logarithm
series for $|z|<1$ and inversion for $|z|>1$. At $|z|=1$ the formula
follows by a radial limit, since $|e^{i\theta}-r|^2=(1-r)^2+
4r\sin^2(\theta/2)$ gives an integrable logarithmic majorant for
$1/2\le r\le1$. Apply the arithmetic-geometric mean inequality
to the squared modulus of $W_n$ and integrate the monomials.

Use the row $R(z)=(1,z,\ldots,z^{d+m-1})$. Form a square matrix with
rows $R(\alpha_j)$ and $R^{(r)}(t)/r!$ for $r=0,\ldots,m-1$.
The absolute determinant is
$$
            |\operatorname{disc}(A)|^{1/2}|A(t)|^m .
$$
To see this directly, in the columns of the corresponding evaluation
map replace the monomials of degree at least $d$ by
$A(X)(X-t)^r$ for $0\le r<m$. This is a triangular change with unit
diagonal. The root rows vanish on the new columns. The remaining
diagonal blocks are a Vandermonde matrix and a triangular matrix
with diagonal $A(t)$. The discriminant is a nonzero integer.

Each root row has Euclidean norm at most
$(d+m)^{1/2}\max(1,|\alpha_j|)^{d+m-1}$. The other rows have norms
bounded by their sums
$$
    \sum_{l=r}^\infty {l\choose r}t^{l-r}
       =(1-t)^{-r-1}=3^{r+1}.
$$
Hadamard's inequality now gives
$$
   |A(t)|^m\le (d+m)^{d/2} M(A)^{d+m-1} 3^{m(m+1)/2}.
$$
Square this bound and apply (1) to obtain (2).

## Effective constants

Suppose $d\le .6214L$. Set $m=\lceil .0095L\rceil$. Both $d+m$
and $196+E(n)$ are at most $1.01L$, and
$\log_3(1.01L)/L<11/156000$ for $L\ge156000$, by monotonicity and
$1.01\cdot156000<3^{11}$. Taking base-three logs in (2) gives
$$
 .6309<\log_3 2\le
 \frac{d}{L}+\frac{m+1}{2L}
      +\frac{(2d+m-1)11}{2m\cdot156000}
 \le .6214+\frac{.0095+2/156000}{2}
      +\frac{(2\cdot .6214+.0095)11}{2\cdot.0095\cdot156000}
 <.6309.
$$
The contradiction proves (3).
