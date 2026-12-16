# Weighted collisions on a short interval of multipliers

Take $L=2^{38}, d=65536, r=52000, M=d+r$ and uniform integers $0\le z<2^d$. The shifted start is $7(1+2^Lz)$ and $T(x)=\lceil3x/2\rceil$. Use the genuine path for the first $L$ steps, giving
$$
 X_z=T^L(7)+7\cdot3^Lz.
$$
Indeed the difference after $i\le L$ steps is $7\cdot2^{L-i}3^iz$. No assumption about the score up to $L$ is needed.

For the following $M$ steps use $2X'=3X+s$ with $s=0$ at even inputs and either sign at odd ones. Let $Z_q$ sum $q^{\#\{s=-1\}}$ over paths with $\sum s\le M/3$, with $0^0=1$. Thus $Z_0$ is the indicator for at most $M/3$ odd inputs on the actual continuation. $Z_{1/64}$ allows both signs locally, keeping the cubic penalty from [the stopped calculation](stopped_pressure.md). It omits all paths that used a minus before time $L$.

I obtain
$$
 \mathbb E Z_0<2^{-3061},\qquad \mathbb E Z_{1/64}<2^{-1028}.
$$
The first failure time belongs to $[L+M-3000,L+M+6000]$ with probability below $2^{-1831}$. Indeed survival to $L$ and failure $m$ steps later imply fewer than $m/3$ odd inputs in those steps. For $m\le M$ add at most $M-m$ odd inputs and for $m>M$ discard the extra positions. Either way the count at $M$ is below $M/3+2000$. The proof below for $q=0$ then loses only a factor $1.53^{2000}<2^{1230}$, simultaneously for the whole interval.

## Sign choices and a weighted second moment

For $v>1$ put $u=v^{-1}+qv$. Majorize the cutoff by $v^{M/3-\sum s}$. Choose a sign $\sigma_i$ independently at each time with minus probability $qv/u$, ignoring the sign at even inputs. Given the signs there is one trajectory per $z$, with parity bits $w$ of length $d$ and $y$ of length $r$. Write $|w|$ for Hamming weight. Summing the ignored signs out gives
$$
 \mathbb E_z Z_q\le v^{M/3}\mathbb E_{\sigma,z}u^{|w|+|y|}.
$$
For fixed signs the first words range bijectively over all binary words since differences halve in 2-adic valuation at each matching parity. Equal second words mean states agree modulo $2^r$ after $d$ steps. Let $C$ be all differences $c=w-w'$ for those ordered collisions. Both projections of $C$ to a half of its coordinates are injective, as proved below.

Put $G_y=\sum_{w\mapsto y}u^{|w|}$. For each difference, dropping the collision requirement gives the product of $g(0)=1+u^2$ and $g(1)=g(-1)=u$ over its coordinates. Cauchy–Schwarz between the two halves and injectivity give
$$
 \sum_y G_y^2\le\sum_{c\in C}\prod_i g(c_i)
 \le ((1+u^2)^2+2u^2)^{d/2}.
$$
A second Cauchy–Schwarz against $u^{|y|}$ now gives
$$
 \mathbb E_z Z_q\le 2^{-d}v^{M/3}
 ((1+u^2)^2+2u^2)^{d/4}(1+u^2)^{r/2}.
$$
Use $v=1.53$ at zero penalty weight and $v=1.48$ at $q=1/64$.

## Integer separation

Writing $D(c)=\sum_{k<d}2^k3^{d-1-k}\sigma_k c_k$, a collision satisfies
$$
 7\cdot3^{L+d}(z-z')+D(c)\equiv0\pmod{2^{d+r}}.
$$
If two differences agree outside $[i,i+h)$, $h=d/2$, $i=0,h$, subtract their congruences. The difference of the two seed differences is divisible by $2^i$. Divide by this power and cancel $3^{d-i-h}$. Distinct differences would yield
$$
 3^{L+i+h}V\equiv U\pmod{2^{d+r-i}},\quad |V|<2^{d-i+4},\quad 0<|U|<2\cdot3^h .
$$
The bound on $V$ includes the factor 7. The last differing digit is nonzero modulo 3, proving $U\ne0$.

[The checker](check_short_pressure.py) uses the extended Euclidean algorithm in [check_projection.py](check_projection.py). It certifies a lattice basis $(x,s),(y,t)$ in $(U,V)$ coordinates by congruences and absolute determinant equal to the modulus, with $x\ge 2\cdot3^h>y\ge0$, $st\le0$, and $|t|\ge2^{d-i+4}$. A combination with coefficients of opposite sign and nonzero second coefficient has $|V|\ge|t|$. Like signs with nonzero first coefficient give $|U|\ge x$. Single basis vectors and their nonzero multiples also violate a bound. This proves both injections. The checker uses rational logarithm intervals for both savings and tests 1,497 small cases with injective projections, including 1,278 with off-diagonal collisions.

This is a finite proportion bound. The point $z=0$ has mass $2^{-65536}$, below both upper bounds.
