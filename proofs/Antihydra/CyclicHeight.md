# Height bounds on the entire first-failure word

Suppose $F$ is the first failure from $(8,0)$. Let $y_i=a_i-1$ and
$u_i=y_i\bmod 2$, so $u_i=1$ at an even step. Set $t=2/3$,
$\beta=3/2$, $K=\sum_{i<F}u_i$, and
$$
 M(X)=\sum_{j=0}^{F-1}u_j X^{j+1}.
$$
Here $F=3K+1$, the last three $u_j$ vanish, and $F>156000$ by the
finite check below. Indeed, the suffix of length $s$ has at most
$\lfloor(s-1)/3\rfloor$ ones by nonnegativity of the credit at its
start. The integer $y_F$ is divisible by 27 by the last three steps.

The exact equations are
$$
 2y_{i+1}=3y_i+u_i,\qquad
 M(t)=2y_F t^F-14,\qquad 7\beta^F\le y_F<8\beta^F.
$$

## A matrix with a variable weight across the endpoint

Let
$$
 a=\lfloor.625F\rfloor,\quad b=\lfloor.363F\rfloor,\quad
 H=2^{\lfloor.008F\rfloor},\qquad L=2^{\lfloor.00045F\rfloor}.
$$
Choose any two integers $r,s$ with $1\le |r|,|s|\le L$ and $3\nmid s$.
Use rows $b<i<F$ and columns $0\le j\le a$. Define
$$
 T_{ij}=\begin{cases}
   s u_{i-j-1} & j<i,\\
   r u_{F+i-j-1} & j\ge i.
 \end{cases}
$$
Then for every nonzero integer vector $q$ with $\max|q_j|\le H$,
$$
                     \sum_i |(Tq)_i|\ge 1.                \tag{1}
$$
In particular the indicated rectangular matrix has rational rank
greater than $.60F$ for every one of these choices of $r,s$.

Write $Q=\sum q_j X^j$ and split $MQ=P_0+X^F P_1$ with
$\deg P_0<F$, $\deg P_1\le a$. If (1) fails choose a nonzero $Q$
of least degree witnessing the failure. Then $V=sP_0+rP_1$ has
degree at most $b$, and every coefficient of $V$ has magnitude
at most $LKH$. Define
$$
     D=r3^F-s2^F,\qquad h=2(ry_F-7s).
$$
The exact equation at $t$ gives
$$
  3^a(hQ(t)-V(t))=D\,3^{a-F}(2y_F Q(t)-P_1(t)).
$$
The left side is an integer. The right side is $D$ times a rational
with denominator a power of three. Since $3\nmid D$, the integer is a
multiple of $D$.

The two height comparisons needed here are
$$
 3^{a+1}H(|h|+LK)< |D|,\qquad
 3^{b+1}LKH< |h|.                                        \tag{2}
$$
For the stated parameters,
$|D|>3^F/2$, $13\beta^F<|h|<17L\beta^F$, and $K<\beta^F$.
Use $.584<\log_2\beta<.585$, $\log_2(4F)<.000125F$, and
$$
 .625(1.585)+.008+.00045=.999075,\qquad
 .363(1.585)+.008+.00045+.000125=.58393.
$$
The first bound in (2) follows from $108<2^{.000925 F}$ and the
second from the displayed sum. These inequalities hold from $156000$
onward. The logarithmic bound follows by monotonicity of
$\log_2(4F)/F$ and the check at $156000$.

Since $\sum_{j\ge0} t^j=3$, the first bound in (2) forces
$hQ(t)=V(t)$. As $3\nmid h$ by $3\mid y_F$ and $3\nmid s$,
the integer $3^b V(t)$ is divisible by $h$. By the second bound in
(2), $V(t)=Q(t)=0$.

Now write $Q=(3X-2)Q'$, $V=(3X-2)V'$ over the integers using
primitivity of $3X-2$. The coefficients of $Q'$ are bounded by $H$
by downward induction from $3q'_{j-1}=q_j+2q'_j$.
In $\mathbb Q[X]/(sX^F-r)$ the identity $sMQ=V$ permits
cancellation of $3X-2$, since $D\ne0$. The representative of
$sMQ'$ of degree less than $F$ is therefore $V'$ of degree at most
$b$. This gives a witness of smaller degree and proves (1).

For the rank assertion take a basis $J$ of the rows. If $k_i$ is
the number of ones in the unweighted row, (1) gives
$$
 (H+1)^{a+1}\le\prod_{i\in J}(1+L H k_i).
$$
Indeed all inputs in the box $[0,H]^{a+1}$ of integers are
distinguished on $J$. For any one row the outputs lie in an integer
interval of length at most $LHk_i$, even with opposite signs of
$r,s$. Since $k_i\le K$ this crude inequality gives rank
greater than $.57F$. To obtain the stated $.60F$, use the following refinement. For rows
$i>a$ the factor $s$ is common and only $1+H k_i$ outputs are possible.
There are at most $a-b$ rows with $i\le a$, so
$$
 (a+1)\log_2 H \le |J|(\log_2 H+.000125F)
                       +(a-b)\cdot.00045F .
$$
In fact $\log_2 H>.00799F$, $a-b<.26201F$, and
$.025(.00799)>.60(.000125)+.26201(.00045)$.

## Full cyclic matrix

Take all $F$ rows and columns, $r=s=1$, and let $h=2(y_F-7)$,
$D=3^F-2^F$. The rank of this matrix is greater than $.6303F$.
More precisely, for
$$
   G=\gcd(M(X),X^F-1)\quad\text{monic},\qquad z=\deg G
$$
one has
$$
    3^{z-3\cdot 2^{\omega(F)-1}}
       < 3^z G(t) \le \gcd(h,D) <16\beta^F,                 \tag{3}
$$
where $\omega(F)$ counts the distinct prime divisors of $F$.

In fact $d=3^z G(t)$ is an integer dividing $D$ and $3^F M(t)$,
by factoring over the integers and clearing denominators in both
factorizations. The latter integer is $2^F h-14D$, so $d\mid h$
since $D$ is odd. This argument includes repeated prime factors.
Also $G$ is a product of cyclotomic polynomials $\Phi_m$ with
$m\mid F$, each with positive value at $t$, since $M(1)=K>0$.
To bound this value, use
$$
      \Phi_m(t)=\prod_{j\mid m}(1-t^j)^{\mu(m/j)},\qquad m>1,
$$
obtained by Möbius inversion. For each fixed $j\mid F$, the
positive exponent in the product for $G(t)$ is at most
$2^{\omega(F)-1}$, since at most this many squarefree divisors of
$F$ have an even number of prime factors. Therefore
$$
   G(t)\ge\left(\prod_{j\ge1}(1-t^j)\right)^{2^{\omega(F)-1}}
      >3^{-3\cdot 2^{\omega(F)-1}}.
$$
For the strict inequality take the first eight factors and use
$1-3t^9$ as a lower bound on the remaining product.

Since $3\nmid F$, for $\omega(F)\ge6$ one has
$2^{\omega(F)}/F\le64/(2\cdot5\cdot7\cdot11\cdot13\cdot17)$.
For at most five prime divisors use $32/F$ instead. With
$\log_3\beta<.3691$ and $\log_3 16<3$, (3) gives
$z<.3697F$. The matrix represents multiplication by $M$
modulo $X^F-1$. Its kernel consists of the multiples of
$(X^F-1)/G$ of degree below $F$, hence has dimension $z$.

## A joint bound using the positions and pair sums of even steps

The following matrix has rank greater than $.970F$. Its three blocks
use the coordinate vectors, the step indicators and the cyclic
convolution of those indicators with themselves. Put
$$
 d=\lfloor .365F\rfloor,\qquad e=\lfloor .2577F\rfloor,\qquad
 k=d-e,\qquad H=2^{\lfloor .006F\rfloor}.
$$
Let $P$ have degree at most $k$, coefficients in $\{-1,0,1\}$,
and $P(t)=3^{-k}$. For existence, start with $n_k=1$ and choose
$p_i$ for $i=k,\ldots,1$ to make $n_{i-1}=(n_i-p_i2^i)/3$ integral.
Set $p_0=n_0$, which has magnitude at most
$3^{-k}+2(1-t^k)<2$. This gives the stated evaluation by substitution.

Use the coefficient vectors modulo $X^F-1$ of
$$
      X^j,\ X^j M(X)\quad(0\le j\le d),\qquad
      X^j P(X) M(X)^2\quad(0\le j\le e)                  \tag{4}
$$
as columns. For example the coefficient of $X^l$ in the cyclic
square counts ordered pairs of even times $i,i'$ with
$i+i'+2\equiv l\pmod F$. Besides the rank assertion, every nonzero
integral combination of (4) with coefficients bounded in magnitude
by $H$ has at least one nonzero entry.

To prove the latter assertion, suppose
$$
        A+BM+CPM^2\equiv0\pmod{X^F-1}
$$
with integer polynomials of degrees bounded respectively by $d,d,e$
and coefficients bounded by $H$. Choose a nonzero triple with the
least possible maximum degree. Since $M(t)\equiv h$ modulo $D$
for $h=2(y_F-7)$ and $D=3^F-2^F$, the integer
$$
             N=3^d A(t)+h3^d B(t)+h^2 3^e C(t)
$$
is a multiple of $D$. Evaluation in these residues is legitimate
since $3$ is invertible there. Each of $3^d A(t),3^d B(t)$ has
magnitude at most $3^{d+1}H<h$, and
$$
         |N|\le 3^{d+1}H(1+h)+3^{e+1}H h^2<D.
$$
Indeed, $.365(1.585)+.006=.584525<\log_2\beta$ and
$.2577(1.585)+.006+.585=.9994545$.
Use $13\beta^F<h<16\beta^F$, $D>3^F/2$.
The first summand is less than $2h^2<3^F/4$ and the second is at
most $768\cdot3^F 2^{-.0005455 F}<3^F/4$.

Therefore $N=0$. Reducing modulo $h$, dividing by $h$, and
repeating proves $A(t)=B(t)=C(t)=0$. Division of all three by
$3X-2$ preserves the congruence and the coefficient bounds, just as
in (1), contradicting minimality.

### Rank from counting integer points

Let $m=2d+e+3$, so $.9877F<m<F$. Select $r$ independent rows
spanning the rows of (4) and denote the resulting matrix by $W$.
Then $W$ separates the $(H+1)^m$ integral points of $[0,H]^m$.
The disjoint half-open unit cubes beginning at their images lie in
$$
                W[0,H]^m+[0,1]^r.
$$
Its volume equals the sum of absolute maximal minors of $[HW\ I_r]$.
For this formula add generating segments one at a time. A segment
of length $l$ increases volume by $l$ times the volume of the
orthogonal projection of the previous sum onto the perpendicular
hyperplane, by integrating the lengths of parallel sections.
The projected sum is again generated by segments. Induction in
dimension gives the determinants containing the new segment, with
the length formula as the one-dimensional case.

Each such minor is bounded by
$$
           H^r 2^{3F} F^{(d+1)/2+3(e+1)/2}.
$$
In fact expand along all columns originating in identity matrices
and take out powers of $H$. Separate the remaining two blocks by
Laplace expansion with at most $2^F$ summands. Any $l$-row minor
of either single circulant for $M$ or $P$ is bounded by $F^{l/2}$
by Hadamard's inequality. A minor of order $l$ of the product of
three such circulants has bound $2^{2F}F^{3l/2}$ by applying
Cauchy-Binet twice. This proves the minor bound. Since there are
at most $2^{2F}$ minors to sum,
$$
    (m-r)\log_2 H\le 5F + (.5(d+1)+1.5(e+1))\log_2 F.
$$
Here $d+1<.366F$, $e+1<.258F$, $\log_2 F<.000125F$ and
$\log_2 H>.00599F$. Thus
$$
     r/F>.9877-(5/156000+.570\cdot.000125)/.00599>.970.
$$
Removing the first $d+1$ rows and the identity columns leaves
rank greater than $.604F$, by pivoting on the identity columns.
