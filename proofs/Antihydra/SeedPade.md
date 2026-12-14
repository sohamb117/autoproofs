# A positive Padé inequality for a first failure from 8

Let $F$ be a hypothetical first failure, $u_i=1-(a_i\bmod2)$,
$y_i=a_i-1$, $\beta=3/2$. Write $B(a,l)=\sum_{j<l}2^j3^{l-1-j}u_{a+j}$.
The two exact height equations are
$$
 2^a y_a=7\cdot3^a+B(0,a),\qquad
 2^l y_{a+l}=3^l y_a+B(a,l).
$$
Thus $7\beta^a\le y_a<8\beta^a$ for $a>0$, and $y_a+1\le8\beta^a$
also at zero. At $F$, $F=3\sum_{i<F}u_i+1$ and each nonempty
suffix of length $t$ has at most $\lfloor(t-1)/3\rfloor$ ones.

**Terminal constraint.** Put
$$
 m=50\left(1+\left\lfloor\frac{267F}{2801\cdot50}\right\rfloor\right),
 \qquad a=F-3m .
$$
For every integer $l\ge0$, $p\ge1$ with $l+p\le a/240$ and
every binary periodic sequence $v$ of period $p$,
$$
 \sum_{i=F-5m+l}^{a-1}|u_i-v_i|
 +\sum_{i=a+l}^{F-1}|u_i-v_i|\ \ge\ 1. \tag{1}
$$
In particular at least one even height occurs in these two strips
outside the central interval, whatever happens in that interval.
The more general bound below uses the exact defect of the central
word and the actual valuations at both ends.

## The linear form

Let $D=3^p-2^p$, $C_i=\sum_{j<p} 2^j3^{p-1-j}v_{i+j}$ and
$z_i=D y_i+C_i$. Periodicity gives $3C_i-2C_{i+1}=Dv_i$.
Hence $2z_{i+1}=3z_i+D(u_i-v_i)$, with $0<z_i\le8D\beta^i$.
For $a+l\le F$, define
$$
 X=2^l z_{a+l},\quad Y=3^l z_a,\quad
 W=X-Y=D\sum_{j<l}2^j3^{l-1-j}(u_{a+j}-v_{a+j}).
$$
In particular $X\le8\cdot3^{l+p}\beta^a$, $|W|<3^{l+p}$.
For the zero pattern of period one, $z_i=y_i$ and $W=B(a,l)$,
so this is directly the original shifted trajectory.

Use any row in the table. Take an even integer $h>h_0$,
$m=ch$, and $x_+=\max(x,0)$. Then
$$
 \boxed{\quad
 2^{-(3m-\nu_2(X))_+}3^{-(2m-\nu_3(Y))_+}
 \le 16m\left(2^{-\alpha m}X+2^{-\sigma m}|W|\right).
 \quad} \tag{2}
$$

| $c$ | $d$ | $g$ | $h_0$ | $\alpha$ | $\sigma$ |
|---:|---:|---:|---:|---:|---:|
|25|17|1.5540|582|4.434|0.060|
|3|2|1.5395|138|4.352|0.111|
|8|5|1.5407|53|4.135|0.297|
|5|3|1.5454|86|4.013|0.412|
|7|4|1.6219|60|3.916|0.579|
|9|5|1.6636|79|3.862|0.669|
|2|1|1.9377|150|3.725|1.021|

### Integer construction

Use Bennett, Filaseta and Trifonov,
[*On the factorization of consecutive integers*](https://personal.math.ubc.ca/~bennett/BFTpaper0207.pdf),
equations (3.1)–(3.4), Lemma 3.1 and Proposition 5.1.
For clarity, the exact gcd input from their Proposition 5.1 and (2.7)–(2.8)
is this: for the listed relatively prime positive $c>d$, $h>h_0$
integral and $n=dh-\delta$, $\delta\in\{0,1\}$,
$$
 G=\gcd_{0\le r\le n}
 \left\{\binom{2n-r}n\binom{m-n-1+r}r\right\}
 \ge g^{dh}.
$$
All entries in the first four columns are taken from that proposition.
Choose $\delta=0$ for $W\ge0$ and $1$ otherwise. This gives
$(-1)^n W=|W|$, because $h$ is even.
Their positive integer indices are $A=C=n$ and $B=m-n-1$,
all positive since $h>h_0$. Their polynomials obey
$$
 P_0(z)-(1-z)^m Q_0(z)=z^{2n+1}E_0(z),\qquad
 Q_0(z)=(-1)^n\sum_{r=0}^n
 \binom{2n-r}n\binom{m-n-1+r}r z^r.
$$
Here $P_0,Q_0$ have degree at most $n$. Comparing coefficients
through degree $n$ gives $G\mid P_0$ coefficientwise. Evaluate at
$z=1/9$, putting
$$
 P=9^nP_0(1/9)/G,\quad Q=9^n Q_0(1/9)/G,\quad
 E=9^m P-8^m Q=9^{m-n-1} E_0(1/9)/G .
$$
These are integers. With $K=(m+n)!/(n!^2(m-n-1)!)$ the integral
formulas give
$$
 |Q_0(1/9)|=K\int_0^1 u^{m-n-1}(1-u)^n(1-8u/9)^n\,du,
$$
$$
 E_0(1/9)=K\int_0^1 u^n(1-u)^n(1-u/9)^{m-n-1}\,du>0 .
$$
The sign choice therefore gives a strictly positive rational
$$
 0<\frac{PX}{8^m}-\frac{QY}{9^m}
 =\frac{EX}{72^m}+\frac{|Q|\,|W|}{9^m}. \tag{3}
$$
Multiplying by $2^{(3m-\nu_2(X))_+}3^{(2m-\nu_3(Y))_+}$
clears both denominators. This proves the lower bound in (2)
for the middle expression in (3).

### Effective upper bounds

Put $\Omega=(c+d)^{c+d}/(d^{2d}(c-d)^{c-d})$ and
$$
 f(u)=u^{c-d}(1-u)^d(1-8u/9)^d,\qquad
 j(u)=u^d(1-u)^d(1-u/9)^{c-d}.
$$
We have $K\le m\Omega^h$: the multinomial coefficient for
$(dh,dh,(c-d)h)$ is bounded by $\Omega^h$ by using probabilities
$(d,d,c-d)/(c+d)$ in the multinomial expansion. The ratio of $K$
to this coefficient is $(c-d)h$ for $\delta=0$ and
$(dh)^2/((c+d)h)$ for $\delta=1$.

The two integrals without $K$ are bounded by $16(\max f)^h$ and
$16(\max j)^h$. Indeed at the maximum of the first integrand
one divides $f^h$ by $u$ for $\delta=0$, or by
$(1-u)(1-8u/9)$ for $\delta=1$. In the former case $u>1/10$,
in the latter $u<3/4$. For the second integrand the divisors of
$j^h$ are $1-u/9$ or $u(1-u)$ respectively, with
$1/4<u<3/4$ in the latter case. These maximum locations follow
by the strictly decreasing logarithmic derivative. For example the
first at $1/10$ for $\delta=0$ is
$10((c-d)h-1)-dh(10/9+40/41)>0$ using
$(c-d)/d\ge8/17$, $h\ge54$.
At $3/4$ for $\delta=1$ it is at most
$4(c-d)h/3-4(dh-1)<0$ since $c-d\le d$.
For the second with $\delta=1$ the derivative at $1/4$ is
$(8/3)(dh-1)-4(c-d)h/35>0$ and at $3/4$ it is negative.

The table exponents satisfy the exact inequalities
$$
 \frac{\Omega\max f}{g^d9^{c-d}}<2^{-c\sigma},
 \qquad
 \frac{\Omega\max j}{g^d9^d8^c}<2^{-c\alpha}.
$$
The accompanying checker bisects each logarithmic derivative zero
30 times with rational arithmetic, bounds each increasing factor
at the right endpoint and decreasing factor at the left endpoint,
and takes thousandth powers to clear the exponents.
Using $9^n\le9^{dh}$ and $9^{m-n-1}\le9^{(c-d)h}$ now gives
$|Q|/9^m\le16m2^{-\sigma m}$ and $E/72^m\le16m2^{-\alpha m}$.
This completes (2).

## Applying the inequality at a first failure

The exact loop in the checker verifies $F>156000$ by iterating
the stated seed recurrence and testing each signed credit.
With $m,a$ as in (1) we have $a\ge110000$, $m\ge14600$ and
$m>(267/2000)a$ by substitution. Thus $h=m/25$ is even and
exceeds 582, and $l+p\le a/240<m/32$.

If the two strips match, $z$ is multiplied by $3/2$ for $2m-l$
steps before $a$ and $3m-l$ steps after $a+l$. The first run
gives $3^{2m-l}\mid z_a$ and the second
$2^{3m-l}\mid z_{a+l}$. Both strips start at nonnegative indices
since $5m<F$. Thus (2) has left side 1. The right side is less
than 1: each term is less than $1/2$ by
$$
 \log(256m)<.0015m,\qquad \log3<1.585,
$$
$$
 4.434>.585(2000/267)+1.585/32+.0015,
 \qquad .060>1.585/32+.0015 .
$$
The first inequality holds at 14600 by integer arithmetic and
$\log(256m)/m$ decreases thereafter. This proves (1).
