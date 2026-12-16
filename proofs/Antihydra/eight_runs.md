# Six runs suffice for a first-failure exception

This is an unconditional refinement of [the ten-run construction](exception.md). It distinguishes a repeated cyclotomic factor after substitution from one present in the original switch polynomial. No distribution hypothesis is needed.

## An offset of one changes the minimum

For positive even $m$, let the first run have length 3 and the seven switches relative to the first be
$$
 0,\ 1,\ 2m,\ 2m+1,\ 4m,\ 5m+1,\ 6m+1.
$$
The word in the original map $H(x)=\lfloor3x/2\rfloor$ is
$$
 E^3 O E^{2m-1} O E^{2m-1} O^{m+1} E^m O^{9m}.
$$
It agrees through seven inputs with $8,12,18,27,40,60,90$. The score at switches, with E worth 2 and O worth $-1$, is
$$
 6,5,4m+3,4m+2,8m,7m-1,9m-1.
$$
Thus its first failure occurs at $n=15m+4$. In shifted coordinates starting at $7A$ this gives $E_n(7A)=5m+1$.

Write $r=2/3$, $w=r^m$ and $B=6m+1$. The alternating sum over switches is
$$
 F=1-r+w^2-rw^2+w^4-rw^5+rw^6
 =\tfrac13(1-w+w^2)^2(1+2w+2w^2).
$$
Consequently
$$
 D=3^B F=g^2(9^m+2\cdot6^m+2\cdot4^m),\qquad
 g=9^m-6^m+4^m.
$$
Here $D$ is odd and $g$ is coprime to 42, since $2/3$ has order six modulo 7 and an even power cannot have order six.

Put $M=2^{15m+1}$ and choose $1\le h<7M$ by
$$
 3^{B+3}h\equiv D/g^2\pmod M,\qquad 8g^2h\equiv1\pmod7 .
$$
Set $u=g^2h$, $x=8u=7A+1$ and $v=(3^{B+3}u-D)/M$. Then $A$ is positive odd, $v$ is a positive multiple of $g^2$, and the height $H_*=3^{B+3}u$ exceeds $Mv$. These congruences realize the word exactly. In the piecewise reference coordinate subtract 0 on E and 1 on O. The prescribed recurrence gives terminal reference difference $3^{9m}v$ by telescoping. Integrality there forces each preceding value to have odd denominator by backward iteration, and power-of-two denominator by forward iteration. Thus every value is integral and the prescribed parities hold. Parity agreement through seven inputs forces $A\equiv1\pmod{128}$ by the stepwise parity bijection.

Since both endpoints contain the square,
$$
 \operatorname{rad}(6uv)\le 6uv/g^3<42H_*/g .
$$
Also $H_*<7\cdot3^{10m+4}2^{15m+1}$ and $g\ge 3^{2m}/2$. Hence
$$
 \liminf_{m\to\infty,\ 2\mid m}\frac1m\log_2
 \frac{H_*}{\operatorname{rad}(6uv)^{1+\epsilon}}
 \ge 2\log_2 3-\epsilon(15+8\log_2 3).
$$
This is positive even for $\epsilon=.11$. The multiplier grows with the horizon. The mechanism requires $g^2\mid u$, impossible for the seed $x=8$ with $u=1$.

## Optimality within the repeated cyclotomic construction

Consider switch times $s_i=p_i m+h_i$ with fixed integers, strictly increasing for large $m$. In $w=r^m$ the signed sum has terms $\pm r^{h_i}w^{p_i}$. Allow any signs, and count terms before collecting. For an odd number of terms, a repeated root of unity requires **at least five terms**, or **at least nine** if all offsets are equal. Thus the six-run construction below and the earlier ten-run example both attain the respective minima for words starting E and ending O. No minimality is asserted for arbitrary sources of square divisors.

Proof. Write $P(w)$ for this Laurent polynomial. It is nonzero since after substituting $r^m$ the least 2-adic valuation is unique. The same holds for every nonempty sublist. At a repeated primitive $d$-th root $\zeta$, both the term sum and the sum weighted by $p_i$ vanish. We descend on $d$ while keeping an odd sublist.

* If $p^2\mid d$ for a prime $p$, separate exponents by residues $j$ modulo $p$. The powers $1,\zeta,\ldots,\zeta^{p-1}$ are independent over $\mathbb Q(\zeta^p)$ by the cyclotomic degree formula. Both sums vanish in each class. Pick an odd class, replace $p_i$ by $(p_i-j)/p$ and use $\zeta^p$. Strict distinctness of affine times for large parameters persists.
* If $p\mid d$ exactly once, write $\zeta=\xi\eta$ with $\xi$ of order $p$ and $\eta$ of order $d/p$. Over $\mathbb Q(\eta)$ the only relation on the $p$ powers of $\xi$ is a multiple of their sum, again by degrees. Thus the class sums evaluated at $\eta$ are all equal, and the weighted class sums are all equal. If any class is empty, descend to an odd class using $\eta$ and the original exponents. Otherwise two singleton classes are impossible, since dividing their weighted sums by their nonzero sums forces equal exponents. For $p\ge5$ this requires at least $2p-1\ge9$ terms.

After these reductions $d$ divides 6. If all offsets agree, remove the common factor. At orders 1 and 2 an odd signed sum cannot vanish. At orders 3 or 6 the square of the cyclotomic polynomial divides the integral polynomial after removing negative powers. Evaluating at $1$ or $-1$, respectively, yields an odd multiple of 9 of absolute value at most the term count.

For arbitrary offsets with at most three terms, at orders 1 and 2 reduce modulo 5. Since $r\equiv-1$, an odd sum of at most three such signed powers cannot vanish. For orders 3 and 6 apply the second reduction with $p=3$. Three nonempty classes would all be singletons, which is impossible. This completes the proof.

## Six runs with the same initial agreement

Use even $m\ge2$, $a=3$ and relative switches $0,1,7m+1,8m+1,10m$. The word is
$$
 E^3 O E^{7m} O^m E^{2m-1} O^{17m+4}.
$$
Its switch scores are $6,5,14m+5,13m+5,17m+3$. Hence $n=27m+7$ is the first failure and $E_n(7A)=9m+2$. This time
$$
 F=1-r+r w^7-r w^8+w^{10},\qquad
 3F=1+2w^7-2w^8+3w^{10}.
$$
The latter polynomial and its derivative vanish at $-1$. Thus $g=3^m+2^m$ satisfies $g^2\mid D=3^{10m}F$ by clearing denominators and using $3\nmid g$. Again $g$ is coprime to 42 since powers with even exponent modulo 7 cannot equal $-1$ for an element of order six.

Repeat the same CRT construction with $B=10m$, $M=2^{27m+4}$ and this new $D,g$. It gives $A\equiv1\pmod{128}$, the same radical estimate and $H_*<7\cdot3^{10m+3}2^{27m+4}g^2$. Consequently
$$
 \liminf_{m\to\infty,\ 2\mid m}\frac1m\log_2
 \frac{H_*}{\operatorname{rad}(6uv)^{1+\epsilon}}
 \ge \log_2 3-\epsilon(27+11\log_2 3).
$$
In particular the ratio diverges for $\epsilon=.01$.

The six-run construction also replaces the nine-term tail in [the arbitrary-prefix argument](exception.md). Keep $Q(z)(1+w^3)(1+w^9)$ and add $w^{13}(1-z+zw^7-zw^8+w^{10})$, where $z=2/3$. The first product has a double zero at $w=-1$ and the new tail has one after specialization. The four copies of $Q$ leave the word in E. For $m\ge2N$ the gap before the tail contributes at least $2(m-N)$ points. The tail loses one point before gaining $14m$, so the first failure still occurs in the final O run when its length is the score plus one. This uses $4\#\operatorname{supp}Q+6$ runs and $B=23m$. Since $d\le2(3+B)+1$, one has $H_*<7\cdot3^{23m+3}2^{69m+7}g^2$. The resulting lower rate $\log_2 3-.01(69+24\log_2 3)$ is positive. Thus even arbitrary fixed surviving prefixes admit this smaller obstruction.

[Exact arithmetic checks](check_offsets.py) verify the switch equations, initial agreement, first failure and a lower bound on the ratio without factoring.

For the six-run samples $m=2,4$, the bound $6uv/g^3$ on the radical is inconclusive for the ratio exceeding one. The checker records this and checks the strict bound for all other samples at exponent 1.01. Run verification uses divisibility of the reference difference by the full power of two in each run and monotonicity of the score therein.
