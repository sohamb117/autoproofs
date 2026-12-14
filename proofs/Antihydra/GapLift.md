# A simultaneous lower bound for small perturbations of the gap polynomial

Let $F=3K+1$ be a first failure from 8, $s_j$ the ordered even times
for $0\le j<K$, $s_K=F$, $g_j=s_{j+1}-s_j$, $y_i=a_i-1$ and
$V=3K+v_2(y_F)$. We have $s_0=0,s_1=1,j\le s_j\le3j$ and
$K\ge52000$, as in HitFactor.md. Set
$$
    p_j=\lceil s_j/3\rceil,\qquad b_j=3p_j-s_j,\qquad
    \beta=3/2,\qquad x_*=8/27.
$$
Take any integers $0\le a_j<2^{30}$ for $1\le j<K$, and put
$$
    L_a(X)=88+\sum_{j=1}^{K-1}4\beta^{b_j}X^{p_j}
                               (1+a_j(27X-8)).
$$
Here $4\beta^{b_j}$ is one of $4,6,9$. The degree $N$ is at most
$K$ and the polynomial is integral. The following constraints hold
simultaneously for all these choices.

1. Exactly one primitive irreducible factor $A_a$ of $L_a$, with
   positive leading coefficient, has a root $8z_a$ with
   $z_a\in\mathbb Z_2$. The root is unique, and
   $v_2(z_a-1/27)=V$.
2. With $d=\deg A_a$ and $e=v_2(A_a(0))$ one has
   $$
       d>\tfrac58 K,\qquad
       |27^d A_a(x_*)|=2^{V+e}w,\qquad
       w\ \text{a positive odd divisor of }y_F.                 \tag{1}
   $$
3. Restrict further to $a_j<2^{\min(30,g_j)}$. For two different
   choices $a,a'$ whose first difference is at $j$,
   $$
      v_2(z_a-z_{a'})=V+s_j+2+v_2(a_j-a'_j).                     \tag{2}
   $$
   In particular all these factors are different. This tests
   $2^{\sum_{j=1}^{K-1}\min(30,g_j)}$ choices for the same prefix
   and terminal height.

## The valuation calculation

The integer polynomial
$$
      R_a(Z)=L_a(8Z)/8
       =11+\sum_{j=1}^{K-1} 2^{s_j-1}3^{b_j} Z^{p_j}
                                     (1+8a_j(27Z-1))
$$
reduces to $1+Z$ modulo 2. Thus for $x,y\in\mathbb Z_2$ with $x\ne y$,
$R_a(x)-R_a(y)$ has valuation $v_2(x-y)$, by factoring the
difference. Reduction modulo every power of two is a bijection by
injectivity, and the unique compatible sequence of roots gives $z_a$.
The seed identity is
$$
    R_a(1/27)=11+\tfrac12\sum_{j=1}^{K-1}(2/3)^{s_j}
        =\tfrac32(2/3)^F y_F .
$$
Its valuation equals $V$, giving the claimed distance.

Factor $L_a$ over the integers, including its content. In each
factor $C$ divide $C(8Z)$ by the largest power of two dividing
all coefficients. These powers multiply to 8, since reduction
modulo two is multiplicative and the product after normalization
reduces to $1+Z$. Exactly one normalized factor reduces to $1+Z$,
all others to 1. Each normalized factor has odd constant term.
In particular the power removed from $A_a(8Z)$ is $2^e$, and all
the valuation $V$ of the normalized product at $1/27$ belongs to
this factor. This proves the exponent in (1).
By multiplicativity of the evaluation after clearing denominators,
$27^d A_a(x_*)$ divides $27^N L_a(x_*)$, the latter equal to
$2^{F+2}3^{3N+1-F} y_F$. Since $3N+1-F\le0$, its odd part divides
$y_F$.

For (2), evaluate $R_a-R_{a'}$ at the odd point $z_{a'}$.
The $j$-th term has valuation $V+s_j+2+v_2(a_j-a'_j)$.
All subsequent terms have valuation at least $V+s_{j+1}+2$.
Since $v_2(a_j-a'_j)<g_j$, the first term determines the valuation.
The difference formula for $R_a$ proves (2). A common factor
$A_a=A_{a'}$ would give two roots in $\mathbb Z_2$ of $R_a$.

## The real estimate with a nonmonic factor

The Mahler measure $M(C)$ includes the magnitude of the leading
coefficient. Since each $p_j$ occurs at most three times, each
coefficient of $L_a$ has magnitude at most
$88+27(1+35\cdot2^{30})<2^{41}$.
The circle mean bound in HeightFactor.md and multiplicativity give
$$
         M(A_a)\le M(L_a)<2^{41}\sqrt{K+1}.
$$
Let $m=\lceil .052K\rceil$. Apply the confluent determinant in
HeightFactor.md to the $d$ distinct roots of $A_a$ and the point
$x_*$ with multiplicity $m$. If $c$ is the leading coefficient,
the determinant in absolute value is
$$
     |\operatorname{disc}(A_a)|^{1/2}
              |A_a(x_*)|^m/c^{d+m-1}.
$$
Indeed the ordinary Vandermonde contributes
$|\operatorname{disc}(A_a)|^{1/2}/c^{d-1}$ and the cross terms
contribute $|A_a(x_*)/c|^m$. The root norms contribute at most
$(d+m)^{d/2}(M(A_a)/c)^{d+m-1}$. The derivative rows, divided by
their factorials, contribute at most $(27/19)^{m(m+1)/2}$ since
$1-x_*=19/27$. Hadamard's inequality and the nonzero integral
discriminant cancel the power of $c$ and give
$$
 (2^{V+e} w)^{2m}\le
    27^{2dm}(d+m)^d(2^{82}(K+1))^{d+m-1}
          (27/19)^{m(m+1)}.                                   \tag{3}
$$
This bound uses the exact divisor in (1) as well.

If $d\le .625K$ then $d+m<K$, $V\ge 3K$, and
$\log_2(K+1)/K\le16/52000$. Taking base-two logarithms in (3)
and dividing by $2mK$ gives
$$
  3\le .625(3\cdot1.585)+
  \frac{.625\cdot16+(.625+.052)\cdot98}{2\cdot.052\cdot52000}
       +\frac{.51}2(.052+2/52000)<3,
$$
using $\log_2(27/19)<.51$ and $\log_2 3<1.585$.
This proves the degree bound.

