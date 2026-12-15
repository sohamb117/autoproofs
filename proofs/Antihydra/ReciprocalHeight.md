# Simultaneous reciprocal estimates for the prefix heights

Assume a first failure $F$ starting at 8. Put $y_i=a_i-1$,
$u_i=y_i\bmod2$, $m=y_F$, $K=(F-1)/3$, $t=2/3$ and $\beta=3/2$.
Then $y_0=7$, $2y_{i+1}=3y_i+u_i$ and $u_i=1$ at exactly $K$
indices $s_0<\cdots<s_{K-1}<F$. The finite check in
check_cyclic_height.py gives $F>156000$. Use binary logarithms
except where the base is specified.

For a rational number $x$ write $D(x)$ for the largest factor
coprime to 6 in its positive reduced denominator. Consider the ratios
$$
       G_j=\frac{m t^{F-s_j}}{y_{s_j}} .
$$
These compare the value from the exact terminal equation with
the value from each prefix. In particular $1\le G_j<1+1/y_{s_j}$.

## Bounds

Set $N=\lfloor\sqrt F/16\rfloor$ and $n=N-1$. There is a block
of $n$ consecutive indices $I$ with $n>.0574\sqrt F$, beginning
after index $\lceil 2K/3\rceil-1$. The following conclusions hold
for that same block.

* For every integer vector $(c_j)_{j\in I}$ with
  $\max|c_j|\le 2^{.01F}$ and $l>0$ nonzero entries,
  $R=\sum_{j\in I}c_j G_j$ satisfies
  $$
       D(R)> 2^{.075 F l}/m.                                   \tag{1}
  $$
  In particular if all entries are nonzero, then
  $D(R)>2^{.0028 F^{3/2}}$.
* The real absolute value also has an effective lower bound.
  Write $a=s_{\min I-1}$, $x=y_a$, $w=s_{\max I}-a$ and
  $b_j=t^{s_j-a}y_{s_j}-x$. Let $k$ be the least nonnegative
  integer with $\sum c_j b_j^k\ne0$. Then $k<n$ and
  $$
    \frac{1}{2(3^w x)^k}
       < |R| < 2n\,2^{.01F} x^{-k}.                             \tag{2}
  $$
* One can choose the coefficients, using only the heights in the
  block and its immediate predecessor, to satisfy simultaneously
  $$
      0<|R|<2^{-.00149 F^{3/2}},\qquad
      D(R)>2^{.00109 F^{3/2}}.                                \tag{3}
  $$

## Choice of the indices

Begin at $j_0=\lceil 2K/3\rceil$. Partition the remaining
$\lfloor K/3\rfloor$ hit indices into successive groups of $N$,
discarding any unused final indices. The number $B$ of groups
satisfies $BN>F/9-2-N$. The sum of their time spans is at most
$F-j_0\le7F/9+1$ since $s_{j_0}\ge j_0$. As
$$
       7.1(F/9-2-N)>7F/9+1
$$
for $F>156000$, some group has time span $w<7.1N$. Take the
first such group and use its last $n$ indices for $I$.
Then $a\ge2(F-1)/9$ and $n\ge\sqrt F/16-2>.0574\sqrt F$.

For $q<p$ iteration gives
$$
  2^{p-q} y_p=3^{p-q}y_q+
       \sum_{i=q}^{p-1}u_i2^{i-q}3^{p-1-i}.                    \tag{4}
$$
The sum belongs to $[0,3^{p-q})$ and is positive when $u_q=1$.
Thus $7\beta^i\le y_i<8\beta^i$ and $x>2^{.129F}$. If $p,q$
are two hit times their heights have greatest common divisor
less than $3^{p-q}$. At every $s_j$ in $I$,
$$
  v_2(y_{s_j})=0,\qquad v_3(y_{s_j})=s_j-s_{j-1}-1.
$$
Indeed the step from $s_{j-1}$ makes the next height a unit at
three and all following steps until $s_j$ multiply by $3/2$.

## The denominator

For $j\in I$ let $H_j$ be $y_{s_j}$ with its factor of three
removed. Define the positive integers
$$
 p_j=H_j/\gcd\left(H_j,\operatorname{lcm}_{i\in I,\ i\ne j}H_i\right).
$$
For each prime $p$ its exponent in $p_j$ is the positive part of
the excess at $j$ over the maximum at the other indices. Hence
the $p_j$ are pairwise coprime. By (4) and the valuation formulas,
$$
 p_j > y_{s_j}3^{-nw}
        > 2^{(.584\cdot2/9-1.585\cdot7.1/256)F}
        > 2^{.085 F}.
$$
The first estimate uses at most $n-1$ pairwise greatest common
divisors and one factor of three of exponent at most $w$. The
second uses $N^2\le F/256$ and $7\beta^a\ge 2^{.584(2F/9)}$.

At a prime dividing $p_j$ with $c_j\ne0$, if $v_p(c_j)<v_p(p_j)$
then the $j$th term of $R/m$ has strictly smaller valuation than
every other term. The exponent of $p$ in $D(R/m)$ is then at
least $v_p(p_j)-v_p(c_j)$. Consequently
$$
    \prod_{j:c_j\ne0} p_j/\gcd(p_j,c_j)\mid D(R/m).
$$
Since $D(R/m)\le mD(R)$, this proves (1). Also
$\log m<3+.585F<.5851F$ and $\sqrt F>394$, giving the stated
bound when $l=n$.

## The real value

By (4), $0<b_j<1$ and $3^w b_j$ is integral. The $b_j$ increase
strictly since each interval starts with a correction. Similarly,
$M=m t^{F-a}$ belongs to $[x,x+1)$ and $G_j=M/(x+b_j)$.
The Vandermonde determinant of the $b_j$ is nonzero, so the
specified $k$ exists and is less than $n$. The moment
$A_k=\sum c_j b_j^k$ has magnitude at least $3^{-wk}$.
The finite geometric series gives exactly
$$
  R=\frac{M(-1)^k}{x^{k+1}}
           \left(A_k-\sum_j \frac{c_j b_j^{k+1}}{x+b_j}\right).
$$
The sum subtracted from $A_k$ has magnitude at most
$n2^{.01F}/x<3^{-wk}/2$, since
$wk\log 3<.044F$, $\log(2n)<.0001F$ and $x>2^{.129F}$.
This proves (2), using $M/x<1+1/x$.

## Simultaneous cancellations

Put $r=\lfloor n/4\rfloor$ and $H=2^{\lfloor .01F\rfloor}$.
On any subset of $I$ of size $h\ge .4n$, consider all vectors of
entries $0,\ldots,H$ supported on this subset. Record the $r$ integers
$$
          \sum_j c_j(3^w b_j)^k,\qquad 0\le k<r .
$$
The number of possible records is at most
$(2nH)^r 3^{wr(r-1)/2}$ and is smaller than $(H+1)^h$.
Indeed
$$
  (h-r)\log H > .15 n\cdot .00999F,\qquad
  r\log(2n)+\tfrac12 wr(r-1)\log 3
      < nF(.0001/4+.044/32).
$$
The latter constant is smaller than $.15\cdot.00999$.
Enumerate until a repeated record is found and subtract the
corresponding vectors. Set aside the nonzero coordinates of
this difference and repeat on the remaining coordinates until
fewer than $.4n$ remain. Summing the differences gives a vector
with more than $.6n$ nonzero entries, coefficients bounded by $H$
and first $r$ moments zero, because the supports are disjoint.

Finally $r>(.0574/4-1/394)\sqrt F$. Applying (2) gives the
first inequality in (3), using
$.129(.0574/4-1/394)-.0101/394>.00149$.
For the second inequality in (3), use (1) and
$.075\cdot.6\cdot.0574-.5851/394>.00109$.

## Small real value and large valuations simultaneously

There is a second, single vector of integers supported on the same
block $I$, now with $\max |c_j|\le 2^{.08F}$, for which the rational
number $R$ satisfies
$$
 \begin{split}
 0<|R|&<2^{-.00132 F^{3/2}},\\
 v_2(R),\ v_3(R)&\ge E=\lceil .00007 F^{3/2}\rceil,\\
 D(R)&>2^{.00150 F^{3/2}} .                                    \tag{5}
 \end{split}
$$
One can select the vector using $F$ and the prefix through the block,
without access to $m$.

To see this, take $H'=2^{\lfloor .08 F\rfloor}$.
The derivation of (2) still applies with $.08$ in place of $.01$,
since $.0801+.044<.129$. For $j\in I$, $d_j=s_j-a$ and
$$
 T_j=\frac{2^w}{x+b_j}=\frac{2^{w-d_j}3^{d_j}}{y_{s_j}},
$$
we have $v_2(T_j)=w-d_j\ge0$ and
$v_3(T_j)=d_j-(s_j-s_{j-1}-1)\ge1$. Thus $T_j$ can be reduced
modulo $2^E3^{F-a+E}$ using a modular inverse of its reduced denominator.

In addition to the $r$ moments, record $\sum c_jT_j$ modulo that
modulus. Use the whole box $[0,H']^n$ of integer vectors.
A collision is guaranteed by the following comparisons:
$$
 \begin{split}
 (n-r)\log H' &> .75n\cdot .07999 F,\\
 r\log(2n)+\tfrac12 wr(r-1)\log 3 &< .0014 n F,\\
 \log(2^E3^{F-a+E}) &< .778\cdot1.585F+
                      2.585(.00007 F^{3/2}+1).
 \end{split}
$$
Indeed $a\ge2(F-1)/9$ and
$$
 (.75\cdot .07999-.0014)\cdot .0574 >
 .778\cdot1.585/394+2.585(.00007+394^{-3}).
$$
Subtracting two vectors with equal records gives nonzero coefficients.
The real upper bound uses
$.129(.0574/4-1/394)-.0801/394>.00132$.
The real lower bound in (2) proves nonvanishing.
Now $R=m t^{F-a}2^{-w}\sum c_j T_j$ and $F-a\ge w$,
so the two valuation bounds follow. The numerator of the reduced
fraction has absolute value at least $6^E$, and the denominator is
coprime to 6. Since $.00132+.00007\log 6>.00150$ this gives (5).

More generally, the identical construction permits arbitrary
nonnegative exponents $E_2,E_3$ instead of $E$ if
$$
 E_2+(F-a+E_3)\log 3
      \le (.75\cdot .07999-.0014)nF .
$$
For instance the unused budget in the valuation at 2 from the
factor $t^{F-a}2^{-w}$ allows $E_2$ in the cost on the left to be
replaced by $\max(0,E_2-F+a+w)$.

## Simultaneous estimates at infinitely many integer arguments

One can also retain the gain at two without spending any extra
coefficient choices. Write $L_j=t^{s_j}y_{s_j}=t^a(x+b_j)$.
Use any nonzero vector from (1), with the same first nonzero
moment $k$ as in (2). List its nonzero indices as
$j_1<\cdots<j_l$, and put $S=\sum_{i=1}^k s_{j_i}$. In particular
$k<l$ by the Vandermonde determinant on these indices.
For **every** odd integer $C\le1$ define
$$
                 Z(C)=\sum_{i=1}^l \frac{c_{j_i}}{L_{j_i}-C}.
$$
Then
$$
 \begin{split}
 0< |Z(C)| &\le \frac{n2^{.01F}}{(7-C)^{k+1}}t^S,\\
 v_2(Z(C))&\ge S,\qquad v_3(Z(C))\ge s_{j_1-1}+1,\\
 D(Z(C)) &\ge \frac{(7-C)^{k+1}3^{S+s_{j_1-1}+1}}{n2^{.01F}}.   \tag{6}
 \end{split}
$$
For the single vector in (3) this gives, throughout that range
of $C$, the effective estimates
$$
 |Z(C)|<2^{-.00150 F^{3/2}},\qquad
 v_2(Z(C))>.00262 F^{3/2},\qquad
 D(Z(C))>2^{.00413 F^{3/2}}.
$$

For nonvanishing use the same finite series as in (2) with
$x$ replaced by $x-C\beta^a\ge6\beta^a>2^{.129F}$, and
$M$ replaced by $\beta^a$. The $b_j$ and their moments are unchanged.
For the upper bound use the polynomial
$B(X)=\prod_{i=1}^k(X-L_{j_i})$. Since $L_j$ is affine in $b_j$,
the sum against the $c_j$ of any polynomial in $L_j$ of degree less
than $k$ is zero. Apply this to the divided difference
$(B(X)-B(C))/(X-C)$, which is identically zero when $k=0$.
It gives
$$
        Z(C)=\sum_{i=k+1}^l
          \frac{c_{j_i}B(L_{j_i})}{(L_{j_i}-C)B(C)} .
$$
For $q<i$, the positive difference $L_{j_i}-L_{j_q}$ is below
$t^{s_{j_q}}$ by (4), and has valuation $s_{j_q}$ at two
because the two heights are odd. All $s_{j_q}$ are positive and
$C$ is odd, so the denominators in this last display are units
at two. Their absolute values are at least $(7-C)^{k+1}$.
This proves the real and 2-adic bounds. The original expression
gives the estimate at three since
$v_3(L_j)=-(s_{j-1}+1)<0=v_3(1)$ and $v_3(C)\ge0$.
The reduced numerator therefore has absolute value at least
$2^S3^{s_{j_1-1}+1}$ and the reduced denominator is coprime to 6.
This yields (6). Finally
$S\ge ka>(.0574/4-1/394)\cdot .2222 F^{3/2}$ for (3), which
gives the stated constants using $\log n<.0001F$.

## A quadratic exponent using a longer interval

Allowing the integer argument to be selected from a finite list
increases the exponent from $F^{3/2}$ to $F^2$. There is a single
nonzero integer vector on the **last** $n'=\lfloor F/6\rfloor$
correction indices, with entries of magnitude at most
$2^{.00045F^2}$, with the following properties. For
$r'=\lfloor F/100\rfloor$ and all but at most $n'-r'-1$ odd
integers $C\le1$, the corresponding reciprocal sum satisfies
$$
 \begin{split}
 0< |Z(C)| &< 2^{-.00051 F^2},\qquad
 v_2(Z(C))>.00166 F^2,\qquad v_3(Z(C))>F/6,\\
 D(Z(C)) &> 2^{.00217 F^2}.                                   \tag{7}
 \end{split}
$$
In particular these inequalities hold together at some
$C\in\{1, -1,-3,\ldots,1-2(n'-r'-1)\}$, and for each such
successful $C$ one has
$$
 \operatorname{lcm}_{K-n'\le j<K}
 \left(\frac{2^{s_j}y_{s_j}-C3^{s_j}}{3^{s_j-s_{j-1}-1}}\right)
    >2^{.00217 F^2}.                                             \tag{8}
$$

Use $a'=s_{K-n'-1}$, $w'=s_{K-1}-a'$, so $a'\ge F/6-4/3$,
$w'<.834F$. For the valuation at three one can use the stronger
$a'\ge K-n'-1+1$ since $s_3=4$ and $s_j\ge j+1$ for $j\ge3$.
Hence $a'+1>F/6$. Repeat the moment construction on this longer
interval using $H''=2^{\lfloor .00045F^2\rfloor}$, moments of
orders 0 through $r'-1$ and one collision. It is enough that
$$
 (n'-r')\log H'' > r'\log(2n')+\tfrac12 w'r'(r'-1)\log3.
$$
Indeed the left side exceeds $.1566\cdot .000449 F^3$, and the
right side is less than
$(.01/156000+.834\cdot .0001\cdot1.585/2)F^3$ using
$\log(2n')<F$.

The proof of the upper bound and valuations in (6) applies with
the new coefficient bound and $k$ replaced by $r'$. There are
at least $r'+1$ nonzero entries by the Vandermonde determinant.
The sum of the first $r'$ selected times exceeds
$.1665\cdot .00999 F^2>.00166F^2$. Upon multiplication by
$\prod_{j=K-n'}^{K-1}(L_j-C)$ the function $Z(C)$ becomes a
polynomial of degree at most $n'-r'-1$ by the moment cancellations
(expand at infinity). It is nonzero, since at any $L_i$ with
$c_i\ne0$ its value is $c_i\prod_{j\ne i}(L_j-L_i)\ne0$.
Thus the number of exceptional arguments is as claimed. Since
$\log n'<F< F^2/156000$, the real exponent is at least
$.584\cdot .00166-.00045-1/156000>.00051$.
The denominator exponent exceeds
$.00051+.00166=.00217$ by the two-adic bound together with the
strict real estimate, giving (7). Finally the integers in (8)
are the exact denominators of $1/(L_j-C)$ by the valuations above.
They give a common denominator by taking their least common multiple.
