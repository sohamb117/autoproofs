# A cumulative bound on correction times and signed discrepancies

Put $y_i=a_i-1$, $u_i=y_i\bmod2$, $t=2/3$, $\beta=3/2$.
Then $2y_{i+1}=3y_i+u_i$ and $y_0=7$.
Suppose $F$ is a first failure. For any $8\,000\,000\le L<F$, write
$J$ for the number of even steps with $L<i<F$. Then
$$
             F\le 1.5851\cdot 1.43^{J} L.                        \tag{1}
$$
The same bound holds when $F$ is replaced by any larger index than $L$.
Hence if $F=3k+1$ is a first failure and $E(n)=\sum_{i<n}u_i$, then
$$
 k\ge E(L+1)+\left\lceil\log_{1.43}\frac{F}{1.5851L}\right\rceil .
$$
The estimate also applies to many different linear combinations of
the steps in the same prefix, with the same constants.

In detail, let $Q(X)=\sum_{j=0}^d q_jX^j$ be integral with
$Q(t)\ne0$, and let $e$ be an integer. Put
$H=|e|+\sum|q_j|$, and require
$$
 d\le L,\qquad 24H\le2^{.0001L},\qquad 7\beta^L>3^d H.
$$
In (1) one may replace $J$ with
$$
 \#\{i:L<i<F,\ \sum q_j u_{i-j}\ne e\}.
$$
More generally define the real number
$$
 \rho=-\log_\beta |Q(t)|.
$$
Even for $d$ comparable with $L$, the conditions
$$
 d\le L,\qquad L-\rho\ge8\,000\,000,\qquad
 24H\le 2^{.0001(L-\rho)}
$$
give the bound
$$
 F-\rho\le 1.5851\cdot 1.43^{J}(L-\rho),                     \tag{1a}
$$
where $J$ now counts the discrepancies of the indicated linear
combination from $e$. This version exploits the actual real value
of the coefficient polynomial at $2/3$.

Here is an explicit family of combinations. For every $d\ge0$
one can choose $q_j\in\{-1,0,1\}$ with $Q(t)=3^{-d}$.
Set $m_d=1$, and in decreasing order of $j=d,\ldots,1$ choose
$q_j$ to make $m_{j-1}=(m_j-q_j2^j)/3$ an integer.
This is unique since $3$ does not divide $2^j$.
Then $m_0=3^{-d}-\sum_{j=1}^d q_j t^j$, so
$|m_0|\le 3^{-d}+2(1-t^d)<2$. Take $q_0=m_0$.
For these combinations (1a) uses $\rho=d\log_\beta3$
and $H\le d+1$ when $e=0$.

## The seed and the two valuations

Use $T_i=i$ for (1) and $T_i=i-\rho$ for (1a).

Iteration gives
$$
 2^i y_i=7\cdot3^i+\sum_{s<i}2^s3^{i-1-s}u_s.
$$
For $0\le i\le F$, write $y_i=\lambda\beta^i-\delta_i$ with
$\lambda=t^F y_F$ and $\delta_i=\sum_{i\le s<F}t^{s-i}u_s/3$.
Then $7\le\lambda\le8$, $0\le\delta_i<1$.
For $i\ge L$ through $F$, put
$$
 z_i=e+\sum q_j y_{i-j},\qquad
 w_i=2z_{i+1}-3z_i=\sum q_j u_{i-j}-e\quad(i<F).
$$
We have $|z_i-\lambda\beta^iQ(t)|\le H$.
For (1), $|Q(t)|\ge 3^{-d}$ and the assumed lower bound at $L$
gives a constant nonzero sign for all these $z_i$.
For (1a), $\lambda\beta^i|Q(t)|\ge 7\beta^{T_i}> H$ since
$\beta^{T_i}>2^{.0001T_i}$.
Multiply $z,w$ by that sign. For (1) we now have
$0<z_i\le 8H\beta^i$ and for (1a) we have
$0<z_i\le 8\beta^{T_i}+H$. In either case $|w_i|\le H$.

List $L$, the $J$ nonzero positions of $w$ strictly between
$L$ and $F$, and $F$, in order. For every consecutive pair $i,s$,
$2^{s-i}\mid2z_{i+1}$, by the homogeneous recurrence from $i+1$
up to $s$. For (1), $2z_{i+1}\le24H\beta^i\le2^{.5851T_i}$.
For (1a), $2z_{i+1}\le24\beta^{T_i}+2H\le 26\beta^{T_i}
\le2^{.5851T_i}$, using $T_i\ge8\,000\,000$.
Thus $T_s/T_i\le1.5851$ since $s-i=T_s-T_i$. For a consecutive triple $v,i,s$, put
$$
 X=2z_{i+1},\qquad Y=3z_i,\qquad W=X-Y=w_i .
$$
The preceding homogeneous steps also give
$$
 2^{s-i}\mid X,\quad 3^{i-v}\mid Y,\quad
 X\le 2^{.5851T_i},\quad |W|\le2^{.0001T_i}.                  \tag{2}
$$

## Three simultaneous tests

For each row below we prove $T_i/T_v\ge p\ \Longrightarrow\ T_s/T_i<r$.
All decimals denote rationals.

|$a$|$b$|$c$|$g$|$\alpha$|$\sigma$|$\tau$|$p$|$r$|
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|36|27|73|.162|3.339|.005|.17555|1.287|1.527|
|46|31|69|.174|3.562|.019|.16430|1.339|1.494|
|17|8|17|.406|4.407|.034|.13295|1.365|1.400|

In particular, any ratio after the first that exceeds 1.43 has
product with the previous ratio less than $1.43^2$.
Indeed for a ratio at least 1.527 use the first row and the individual
cap 1.5851. From 1.494 up to 1.527 use the second row and the cap
1.527. Below 1.494 but above 1.43 use the last row and the cap 1.494.
The products $1.287(1.5851),1.339(1.527),1.365(1.494)$ are all
less than $1.43^2$. Multiplying the consecutive ratios, from right
to left group any ratio above 1.43 with its predecessor if available.
A remaining first ratio is at most 1.5851. There are $J+1$ ratios,
which proves (1) and (1a). For the original steps use $Q=1$, $e=0$.

## Asymmetric integral construction

Here is a verification of the three tests. Use
Bennett, Filaseta and Trifonov, [*On the factorization of consecutive
integers*](https://personal.math.ubc.ca/~bennett/BFTpaper0207.pdf),
equations (3.1)–(3.4), Lemmas 3.1, 5.2 and 5.4. The unequal
degrees in the first two rows use different powers of 8 and 9.

Write $D=b+c$, $S=a+b+c$, and take $h$ the greatest integer with
$Dh\le \tau T_i$ of parity even for $W>0$ and odd for $W<0$.
The middle index is an event, so $W\ne0$.
Put $M=Dh$, $A=ah$, $B=bh$, $C=ch$, $m=B+C+1$, $n=A+B+1$.
Then $M>\tau T_i-2D>10^6$, all three indices $A,B,C$ are
positive integers and $C$ has the parity of $h$.

The cited integral identities give polynomials $P_0,Q_0,E_0$ with
$$
 P_0(z)-(1-z)^mQ_0(z)=z^{A+C+1}E_0(z),\qquad
 Q_0(z)=(-1)^C\sum_{j=0}^A
   \binom{A+C-j}C\binom{B+j}j z^j.
$$
Their degrees are at most $C,A,B$ respectively.
With $G$ the gcd of the displayed binomial products, $G$ divides
every coefficient of $P_0$ by comparing through degree $C$.
Consequently the following are integers:
$$
 P=9^C P_0(1/9)/G,\quad Q_*=9^A Q_0(1/9)/G,\quad
 E=9^nP-8^mQ_*=9^B E_0(1/9)/G .
$$
The integral formulas at $z=1/9$ are
$$
 |Q_0(1/9)|=K\int_0^1 f(u)^h\,du,\qquad
 E_0(1/9)=K\int_0^1 j(u)^h\,du>0,
$$
with $K=(Sh+1)!/(A!B!C!)$ and
$$
 f(u)=u^b(1-u)^c(1-8u/9)^a,\qquad
 j(u)=u^a(1-u)^c(1-u/9)^b.
$$

### The common divisor

For $1\le k\le120$, put $b_x=\lfloor xk/S\rfloor$ for
$x=a,b,c$ (count multiplicities), $l_k=\max_x x/(b_x+1)$
and $r_k=S/k$. Use the indices with $\sum b_x=k-2$.
BFT Lemma 5.2 for these positive $A,B,C,k$ gives $p'\mid G$
for every prime $hl_k<p'\le hr_k$. These intervals are disjoint
because $l_k\ge S/(k+1)$ by taking a weighted average, and
$l_k<r_k$.

Put $h_0=10^6/D$, and let $\theta$ use natural logarithms.
For $1\le x\le10^{11}$, BFT Lemma 5.4 gives
$x-2.072\sqrt x<\theta(x)<x$. For $x\ge10^8$ it gives
$|\theta(x)-x|\le.000213x$. Here $h\ge h_0$ and $h_0 l_k>1$.
Thus at every size of $h$ under consideration,
$$
 \frac{\ln G}{h}\ge\sum_k
 \max\left(0,(1-\eta_k)r_k-1.000213 l_k\right),
 \qquad
 \eta_k=\max(.000213,2.072/\sqrt{h_0r_k}).
$$
The checker verifies that the right side exceeds $.694 Dg$
by rational comparisons, replacing $1/\sqrt x$ by the upper bound
$10^8/\lfloor10^8\sqrt{x}\rfloor$. Since $\ln2<.694$,
this proves $G\ge2^{gM}$.

### Real estimates and use of the two valuations

Let $\Omega=S^S/(a^a b^b c^c)$. By the multinomial expansion with
probabilities $a/S,b/S,c/S$, we have $K\le(Sh+1)\Omega^h$.
The checker establishes
$$
 \Omega\max f/9^b<2^{(g-\sigma)D},\qquad
 \Omega\max j/(8^D9^a)<2^{(g-\alpha)D}.
$$
For each function it bisects the unique zero of its strictly
decreasing logarithmic derivative, bounding the increasing factor
at the upper endpoint and decreasing factors at the lower endpoint.
Taking powers of 1000 clears all rational exponents. Therefore
$$
 |Q_*|/9^n\le(Sh+1)2^{-\sigma M},\quad
 E/(8^m9^n)\le(Sh+1)2^{-\alpha M}.
$$

If $T_i/T_v\ge p$ and $T_s/T_i\ge r$, the table gives
$$
 2n\le2(a+b)\tau T_i/D+2<(1-1/p)T_i\le i-v,\quad
 3m\le3\tau T_i+3<(r-1)T_i\le s-i .
$$
By (2), $PX/8^m-Q_*Y/9^n$ is an integer. The chosen parity
makes this integer strictly positive, since it equals
$$
 \frac{EX}{8^m9^n}+\frac{|Q_*||W|}{9^n}.
$$
On the other hand $Sh+1<T_i$, $\log_2(8T_i)<T_i/100000$, and
$$
 \alpha M>.58511T_i,\qquad \sigma M>.00011T_i
$$
by the table and $M>\tau T_i-2D$. The logarithmic inequality holds at
$8\,000\,000$ by integer comparison and afterwards by monotonicity
of $\log_2(8T_i)/T_i$. Both summands are below $1/8$, a contradiction.
This proves the tests and the cumulative bound.
