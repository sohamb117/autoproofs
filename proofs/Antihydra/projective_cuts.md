# Three separated blocks on any homogeneous surface through degree three

This research argument assumes the rational-point case of [Theorem A in the reported December Vojta manuscript](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L239-L251). I have not audited the theorem. The last step uses the [pair escape lemma](pair_escape.md), based on the classical p-adic Subspace Theorem. All heights and logarithms are binary.

## Result

Write $a=2/3$, $b=\log 3$, $\alpha=b-1$, $d_0=7$, $2d_{l+1}=3d_l+w_l$, $w_l=d_l\bmod2$, $U_l=a^l d_l$. Take $0<i<j<N$ with $w_i=w_j=1$, and put
$$
 X=U_i,\quad Y=U_j,\quad Z=U_N,\quad t=Y/X,\quad z=Z/X.
$$
Let $I,J,K$ be one plus the last one before $i,j,N$. These are the exact denominator exponents at 3. Put $Z=2^Nv/3^K$ in lowest terms. Let $R$ be the radical of 42 and the reduced numerators of $X-7,Y-X,Z-Y,Z$. These give the three original block coefficients and $v$ up to powers of 2 and 3.

**Claim.** Fix a nonzero homogeneous polynomial in $X,Y,Z$ over the rationals of degree at most three. Along any samples where it vanishes and $i,j-i\to\infty$, we have
$$
 \log R\ge \log(2^N v)-o(N).
$$
In fact degree at most two permits no such infinite sequence. This covers equations nonlinear in $Z$. It does not cover an inhomogeneous equation in $X,Y,Z$, which could arise from a homogeneous equation also involving an independent constant seed term.

The argument has two general tests for higher degrees. The first uses local orders at three places. The second uses the four lines $X=0,Y-X=0,Z-Y=0,Z=0$. The degree is the plane degree, so the test differs from [counting distinct points above ratios](curve_radical.md).

## 1. Local orders and projective height

Suppose a countersequence exists. Restrict to one geometrically integral component of degree $d$ with infinitely many samples. This is possible since a component not defined over the rationals has rational points only in intersections with conjugates. The points $[1:t:z]$ approach $[1:1:1]$ without reaching it and eventually avoid any fixed finite set. They lift to rational points $P$ on the smooth projective normalization $C$. By compactness pass to limits there at infinity, 2 and 3. Denote the projective height by $H$. Clearing by $3^K$ and removing the common $2^i$ gives
$$
 H\le bK-i+O(1). \tag{1}
$$
Here $K\le N\le v_2(Z)$.

At infinity the orders of $t-1$ and $z-t$ at the limiting point are positive integers $c,h$ at most $d$. Indeed the two functions have magnitudes between constant multiples of $a^i,a^j$ respectively by summing the digits starting at ones. Local expansion in a uniformizer gives $j=(h/c)i+O(1)$, so $h>c$. Set $p=h/c-1$.

At 2, $v_2(t)=j-i$ and $v_2(z)=v_2(Z)-i>j-i$. The limiting point lies above $[1:0:0]$. Write $A,B$ for the respective orders of $t,z$ there. Then
$$
 1\le A\le B\le d,\quad v_2(Z)=i+(B/A)pi+O(1),\quad h+A\le d. \tag{2}
$$
The last inequality counts zeros of the line $Z-Y$ on $C$ at two distinct geometric points. The normalized projective map is birational and its hyperplane bundle has degree $d$.

At 3 we have $|z|_3=3^{K-I}$, $|t|_3=3^{J-I}$ with $K>J>I$. If $K-I$ is unbounded pass to a subsequence tending to infinity. Then $z$ has pole order $f\le d$ at the limit. Otherwise the contribution below from $K-I$ is bounded and can be omitted. All local limiting points used are algebraic since they lie in finite fibers of fixed nonconstant functions.

## 2. Applying the curve inequality with no genericity problem

Let $D_0$ be a fixed reduced divisor containing all points above the relevant special fibers at the three places, closed under conjugation. For example use the union of intersections with $X,Y,Z,Y-X,Z-Y=0$. For the rational points $P$ outside this divisor the truncated count away from $S$ is at most the height of $D_0$ minus the sum of its local heights at $S$, up to a constant. Apply Vojta on $C$ with $S$ containing the three places and bad primes. Its exceptional set is finite. The sum of local heights at the three places is thus at most $(2-2g)H/d+o(i)$, where $g$ is the genus. Here $H=O(i)$ by (1),(2). Heights of a divisor of degree $e$ agree with $eH/d$ to $o(i)$, by adding and subtracting an arbitrarily small positive rational multiple of the hyperplane divisor to obtain the two ample comparisons. Other fixed local terms of the effective divisor are bounded below.

The archimedean contribution is $\alpha i/c+O(1)$ and the contribution at 2 is $pi/A+O(1)$. The third is $b(K-I)/f+O(1)$ when $K-I\to\infty$. Positive genus is impossible. The genus-zero curve has a rational point, hence [is a projective line](https://stacks.math.columbia.edu/tag/0C6L). Passing to limits $k=\lim K/i$ and $r=\lim I/i$ yields
$$
 \boxed{ \frac{\alpha}{c}+\frac pA+\frac{b(k-r)}{f}
 \le \frac{2(bk-1)}d,\qquad
 1\le k\le1+pB/A,\qquad r\le1. } \tag{3}
$$
When $K-I$ stays bounded set $f=d$ in this inequality, since $k=r$. Its left side is positive even without the last term.

## 3. The low degrees

Equations (2) and $h>c\ge1$ require $d\ge3$. For $d=3$ they force $h=2,c=A=1,p=1$. If $K-I$ is bounded then $k=r=1$ and (3) fails. Otherwise replace $r$ by 1 and $f$ by 3 to weaken (3). This gives $3b+b(k-1)\le2(bk-1)$, hence $k\ge2+2/b>3$. Therefore $B=3$. If $f\le2$ then (3) gives $b+b(k-1)/2\le 2(bk-1)/3$, or $k\ge3+4/b>4$, impossible. Thus $f=3$.

The line $Z=0$ meets the normalization only at the limit at 2, with multiplicity three. The same holds for $X=0$ at the limit at 3 because the pole order of $z$ uses the entire degree. Both points are rational by uniqueness. The archimedean point is also rational since it consumes two of the three zeros of $Z-Y$. Put these points at $0,\infty,1$ in a rational coordinate $v_0$. Then
$$
 z=v_0^3,\qquad t=v_0^3-\lambda v_0(v_0-1)^2
$$
for a nonzero rational $\lambda$, by the orders of $z-t$. In fact $\lambda>0$ from the real signs.

If $\lambda=1$ then $t=2v_0^2-v_0$. Let $l=-v_3(v_0)\to\infty$. We have $J-I=2l$, $K-I=3l$. Each $S_I=2a^{-I}X=2d_I$, and analogously $S_J,S_K$, is 1 modulo 3 since the preceding input is odd. Yet
$$
 S_J/S_I=a^{2l}t\equiv 2(a^l v_0)^2\equiv2\pmod3,
$$
impossible.

Otherwise the four projective lines in the introduction give five distinct points. They are $0,1,\infty$ and the two roots of
$$
 (1-\lambda)v_0^2+(1+\lambda)v_0+1,
$$
since $t-1$ is $v_0-1$ times this quadratic. Its discriminant $\lambda^2+6\lambda-3$ has no rational zero and the quadratic is nonzero at both 0 and 1. The next section gives the radical bound with equality in its degree requirement.

## 4. Projective boundary criterion in any degree

Write $D_1$ for the reduced preimage on $C$ of $X(Y-X)(Z-Y)Z=0$. The sufficient condition is
$$
 \boxed{2g-2+\#D_1\ge d.} \tag{4}
$$
Use the product of the first-coordinate projective line and $C$ with the three fibers $X=0,7,\infty$ and the pullback of $D_1$. The points are eventually outside every proper closed subset by projection to the pair $(X,Xt)$ and [pair escape](pair_escape.md). The log canonical height is at least $H(X)+H-o(N)$ by (4). Apply Vojta on this product.

Outside a fixed finite set, a boundary contact is counted in $R$ unless $Z$ is a unit and $X$ is a nonunit. Indeed if all three orbit coordinates vanish on reduction the prime is already counted by $Z$. Otherwise they give the primitive reduction and every projective contact except $X=0$ gives a target numerator. The three fibers in the first coordinate cause no other issue. Every missing prime divides $G=\gcd(\operatorname{num}X,\operatorname{den}z)$ since $Xz=Z$. Exact fraction reduction gives
$$
 H(X)+H\ge H(X)+H(z)\ge H(Z)+\log G.
$$
This cancels the cost of all missing primes. As $H(Z)=\log(2^N v)$ the claim follows.

## Scope and tests

[The checker](check_projective_cuts.py) verifies all integral order possibilities through degree three against (3) using rational bounds for $b$, 4,851 instances of the cubic factorization, and 6,200 orbit triples including 5,051 with missing primes. These are finite checks of individual steps. They do not verify the geometric proof. The result does not bound exceptional degrees in higher abc and does not prove survival.
