# Fourier cancellation for Antihydra first-passage residues

This note is self-contained. The forest convention agrees with
`proofs/Antihydra/Counts.lean` at commit
`63741ea7a4640fe7bac6cd194abec2ecbb04f631`. The argument below is a
mathematical proof, with a separate small-case check in Python.

## Statement

Fix any $k\ge0$ through which seed 8 has nonnegative credit. Put
$s=1+b_k$, and vary the initial height over $8+2^k z$ for integers
$z\ge0$. For $m\ge0$ put $L=3m+s$. Let $S$ be the set of residues
$z\bmod 2^L$ giving **first** failure at $k+L$. Write
$e(x)=\exp(2\pi i x)$ and
$$
 A(h)=|S|^{-1}\sum_{z\in S}e(hz/2^L).
$$
For $0<h<2^L$ put $D=L-v_2(h)$ and
$$
 J(D)=\#\{j\in\mathbb Z_{\ge0}:18\cdot4^j\le D\},\qquad
 t=\min(J(D),\lfloor m/12\rfloor).
$$
Then
$$
 |S|=\frac{s}{L}\binom{L}{m},\qquad
 |A(h)|\le\left(1-\frac{m^2}{256 L^2}\right)^t. \tag{1}
$$
In particular, if $s\le3m$ the right side is at most
$(1-1/9216)^t$. This gives decay by a power of the conductor
**exponent** $D$, uniformly in the odd part of the frequency. Indeed
$m\ge D/6$ in this case, and $J(D)$ grows logarithmically in $D$.

## Encoding and counting

Let $y_i=a_i-1$ and let $u_i$ be 1 for even $a_i$ and 0 otherwise.
Then $2y_{i+1}=3y_i+u_i$, $u_i=y_i\bmod2$, and credit changes by
$3u_i-1$. Two initial shifted heights differing by $2^k z$ differ
after $i\le k$ steps by $3^i2^{k-i}z$, by induction. Thus they have
the same first $k$ bits. Put $Y=y_k$ for seed 8. A suffix word
$w_0,\ldots,w_{L-1}$ requires
$$
 z\equiv -3^{-k}\left(Y+\sum_{i=0}^{L-1}2^i3^{-i-1}w_i\right)
 \pmod {2^L}. \tag{2}
$$
Here inverses are modular. Iteration proves necessity. Two distinct
words first differing at $i$ have right sides differing by an odd
multiple of $2^i$, hence this map is injective. Every residue has an
actual suffix, so it is a bijection.

A word starts with $s$ slots, changes their number by $3w_i-1$, and
must keep it positive up to but excluding the final time, then end at
zero. This forces exactly $m$ ones. Write $F_m$ for its count at fixed
$s$. To prove the formula in (1), split by the first bit to get
$F_m(s)=F_m(s-1)+F_{m-1}(s+2)$ for $s,m>0$. The boundary values
are $F_0(s)=1$ and $F_m(0)=0$ for $m>0$. Substituting the formula
on the right and dividing by $\binom Lm$ gives
$$
 \frac{(s-1)(L-m)+(s+2)m}{L(L-1)}=\frac{s}{L}.
$$
Induction on length proves the count.

## Finding disjoint places with a phase difference

Swapping a one at $i$ with a zero at $i+1$ changes the character
argument, up to sign, by
$$
 x_i= h2^i3^{-k-i-2}/2^L\pmod1.
$$
For $1\le d\le D$, take the centered representative
$r_d\in[-1/2,1/2)$ of $x_{D-d}$. It is an odd multiple of $2^{-d}$,
and $2r_{d+1}-3r_d$ is integral. If both absolute values are below
$1/5$, that integer has magnitude strictly below 1, so
$r_{d+1}=3r_d/2$.

For $a=6\cdot4^j$ with $3a\le D$, some $a\le d<3a$ has
$|r_d|\ge1/5$. Otherwise
$$
 |r_{3a-1}|\ge 2^{-a}(3/2)^{2a-1}=(2/3)(9/8)^a>1/5.
$$
Choose one such $d$ per interval. Consecutive intervals are separated
by at least $a+1\ge7$ in index. At $i=D-d$, mark positions
$i-1,\ldots,i+4$. They start at or after 0 since $d<D$, and end at
or before $L-2$ since $d\ge6$. Retain any $t$ of these disjoint marks.

## Cancellation under the first-passage constraint

At each mark use the pair of words
$$
 110000,\qquad 101000.
$$
Both have total change zero and all partial changes nonnegative.
The differing bits occupy $i,i+1$. Every occurrence can therefore be
swapped independently without changing admissibility. In each orbit
of swaps the average character magnitude is
$\prod |\cos(\pi r_d)|$ over the marks having either word. Each
factor is at most $7/8$. Indeed $\cos(\pi/5)=(1+\sqrt5)/4<7/8$
(the identity follows by factoring
$4c^3-3c=1-2c^2$ for $c=\cos(\pi/5)>0$).
If $X$ counts the marked occurrences, the triangle inequality gives
$|A(h)|\le\mathbb E[(7/8)^X]$ under uniform admissible words.

A prescribed set of $j$ marked occurrences has $2^j F_{m-2j}$
realizations. Delete the neutral words to get the shorter path.
Conversely insert the chosen words at the recorded locations, which
are before the final step. This remains valid for adjacent marks.
Thus with $c=1/4$ the unnormalized weighted count is
$$
 B_t(m)=\sum_{j=0}^t\binom tj(-c)^j F_{m-2j}.
$$
The expression is nonnegative whenever $6t\le L-1$ and $2t\le m$,
by the same interpretation with arbitrary disjoint marks.

For $t>0$, compare with an unconstrained binary word of length $L-1$
and weight $m-1$. Define
$$
 G=\sum_{j=0}^t\binom tj(-c)^j\binom{L-1-6j}{m-1-2j}.
$$
This is its total weight using the same two words and penalty $7/8$.
By the count formula, $s\binom{L-1-6j}{m-1-2j}=(m-2j)F_{m-2j}$.
Consequently
$$
 sG=m B_t(m)+2ct B_{t-1}(m-2)\ge m B_t(m).
$$
The shorter count is valid since $12t\le m$. Dividing by
$mF_m=s\binom{L-1}{m-1}$ bounds the constrained expectation by
the unconstrained one. This step avoids a growing loss from conditioning
on first passage.

Expose the marked blocks successively in the unconstrained model.
For either prescribed pattern, along its six draws the supply of ones
before any required one is at least $m-1-(6t-1)\ge m/2$.
The corresponding zero supply is at least $L-m-(6t-1)\ge L/2$
since $L\ge3m$. All denominators are at most $L$. Conditional on
any earlier blocks, the two patterns together thus have probability
at least $2(m/(2L))^2(1/2)^4=m^2/(32L^2)$. Each occurrence reduces
the weight factor by $1/8$. Iterating conditional expectations proves
(1). When $t=0$ the triangle inequality suffices, including $m=0$.

## What the bound resolves

For any integer $2\le R\le 2^L$, set
$D_*=L-\lfloor\log_2(R-1)\rfloor$, and let $B$ denote the bound in
(1) with $D=D_*$. For any real center $x$, uniform $z\in S$ satisfies
$$
 \Pr\big(\|z/2^L-x\|_{\mathbb R/\mathbb Z}\le 1/(2R)\big)
 \le \frac{\pi^2}{4}\big(1/R+(1-1/R)B\big).
$$
Indeed expand the squared modulus of
$R^{-1}\sum_{j=0}^{R-1}e(j(z/2^L-x))$. The diagonal contributes
$1/R$ and each off-diagonal frequency has conductor exponent at least
$D_*$. On the specified arc the modulus is at least $2/\pi$ by the
geometric sum and $2u\le\sin(\pi u)\le\pi u$ on $[0,1/2]$
(with value 1 for the modulus at zero).

For fixed $k$ this proves anti-concentration on shrinking arcs, for
example $R=2^{\lfloor L/2\rfloor}$ as $m\to\infty$. But a single
candidate has mass $1/F_m$. Magnitudes alone cannot exclude $z=0$.
Translating $S$ preserves every magnitude, and $0<|S|<2^L$ allows
translations both containing and avoiding zero. This is an obstruction
to this inference, not a claim that translations preserve (2) at
fixed $Y$.

The outstanding arithmetic condition for seed 8 is phase-sensitive.
For every $m\ge0$ one needs
$$
 \sum_{h=0}^{2^L-1} A(h) < 2^L/F_m.
$$
By the finite geometric sum the left side is real and equals either
zero or $2^L/F_m$ according as $0\notin S$ or $0\in S$. This is an
exact restatement, not an effective cutoff. No finite bound on $m$
is obtained here.
