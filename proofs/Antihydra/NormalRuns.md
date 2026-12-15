# Long runs with normal digits at both ends

Write $T(y)=\lceil3y/2\rceil$ and $u(y)=y\bmod2$. The shifted
Antihydra seed is 7. A step earns $g(y)=3u(y)-1$ credits.
Here and below logarithms are binary.

A sequence of positive integers tending to infinity is called normal
in base $b$ in this note if in its individual standard expansions
the overlapping frequency of each fixed word of length $l$ tends
to $b^{-l}$. Digits may be read low first since reversal permutes
words of each length. The definition concerns a sequence of finite
words, without concatenating them.

## The construction

Given any positive seed $s$, there are computable sequences of
positive integers $x,t,k$ with $t\to\infty$, $k\to\infty$ and
$t=o(k)$, with the following properties. Put $w$ equal to the
first $t$ bits of the true $T$ orbit from $s$ and $Y=T^{2t+k}(x)$.

* $x\equiv s$ eventually modulo each fixed positive integer.
* The first $2t+k$ bits from $x$ are exactly $w0^kw$.
* $\log x=k+o(k)$ and $\log Y=k\log 3+o(k)$.
* Both sequences $x,Y$ are normal in every fixed integer base.

In particular, the credit change is $-k+o(k)$. Matching an arbitrarily
long true prefix of 7 and imposing such digit frequencies simultaneously
does not prevent failure at a different seed. The initial size here
is optimal to first order: if $T^t(x)$ begins $k$ even steps then
$2^k\mid T^t(x)$, whereas $T^t(x)\le (3/2)^t(x+1)$.

### Fixing the word

Choose $t$ arbitrarily large with $u(T^{t-1}s)=1$.
These indices are unbounded since an eventual even tail forces
a positive integer divisible by every power of two. Put
$$
 A=\sum_{j<t}2^j3^{t-1-j} w_j.
$$
Then $3\nmid A$, and $v_2(A)=v_2(s)$ for $t>v_2(s)$ by
$2^t T^t(s)=3^t s+A$.

Fix for now an odd modulus $M$. The prescribed bits are realized
by exactly one residue modulo $2^{k+2t}$: in the iterated equation
the coefficient of the initial integer is odd and changing the
first differing bit changes the payload by an odd multiple of
the corresponding power of two. Equivalently the two lifts of
any prefix give opposite next bits. Impose also $x\equiv s\pmod M$.
The Chinese remainder theorem gives a unique representative
$0\le x_0<M2^{k+2t}$. With $C=M2^{2t}$ and $C'=M3^{2t}$,
$$
 x=x_0+C2^k z,\qquad Y=T^{2t+k}(x_0)+C'3^k z. \tag{1}
$$
Indeed the difference evolves by $3/2$ for all the prescribed steps.
Also $x\equiv s\pmod{2^t}$, and
$$
 x\equiv-A/3^t\pmod{2^{t+k}},\qquad
 Y\equiv A/2^t\pmod{3^{t+k}}. \tag{2}
$$
The first congruence uses $2^k\mid T^t(x)$. For the second,
$T^{t+k}(x)=3^k(T^t(x)/2^k)$ and then the last word is $w$.

Choose a small rational $0<\eta<1/10$, and let $z$ range uniformly
from $2^{\lfloor\eta k\rfloor}$ to $2^{1+\lfloor\eta k\rfloor}-1$.
Each integer in (1) has the form $V=V_0+C_p p^k z$ with
$p=2$ or 3, $C_p$ fixed, and $0\le V_0=O_{M,t}(p^k)$.
Thus $\log V=(\log p+\eta)k+O_{M,t}(1)$.

### The bases that are powers of $p$

For $b=p^a$, all but $O_{M,t,b}(1)+\eta k/a$ digits, up to
rounding, are forced by (2). For fixed $t$ their limiting word
frequencies as $k$ grows are those of the indicated rational
in base $b$, interpreted modulo powers of $b$. These limiting
frequencies approach uniform as $t$ grows.

Here are the details. After reduction, the denominator in (2) is
$q^v$ for the other prime $q$, with $v=t$ or $t-v_2(s)$.
Take $v>0$. Reading off the lowest digit $d$ changes the current
numerator $h$ to $(h-dq^v)/b$. Eventually $-q^v<h<0$:
after $i$ steps the numerator lies between
$h_0/b^i-q^v(1-b^{-i})$ and $h_0/b^i$, and it stays integral
and prime to $q$. In this interval iteration is multiplication by
$b^{-1}$ modulo $q^v$, with unique representatives. Fix an even
positive $e$ with $b^e\equiv1\pmod q$ and also $b^e\equiv1\pmod4$
when $q=2$, and let $c=v_q(b^e-1)$. For $v>c$ the powers of $b^e$
run over exactly the class $1\pmod{q^c}$ modulo $q^v$:
raising to the $q$th power increases the valuation of the
difference from 1 by exactly one by binomial expansion, giving order
$q^{v-c}$. In each phase modulo $e$ the numerators therefore
run uniformly over one arithmetic progression of length $q^{v-c}$
and step $q^c$. The next $l$ digits are determined bijectively by
$h\bmod b^l$, so the count of each word differs from its uniform
share by at most one in this progression.

### All remaining bases

Fix $b$ with a prime divisor different from $p$. For fixed
$0<\delta<\log p/2$, any nonzero fixed integer $h$, and
$$
 2^{\delta k}\le b^i\le p^k2^{-\delta k},
$$
we have uniformly for all sufficiently large $k$
$$
 \left\|h C_p p^k/b^i\right\|_{\mathbb R/\mathbb Z}
 >2^{-\eta k/2}. \tag{3}
$$
To see this we use the rational $S$-adic Subspace Theorem in the
following form (Schlickewei, as stated for instance in
[Evertse–Ferretti, (1.1)](https://arxiv.org/pdf/1008.2340)).
For a finite set of places of $\mathbb Q$ including infinity,
at each place take $d$ independent rational linear forms in $d\ge2$
variables. For every $\varepsilon>0$ the nonzero rational vectors $x$
with
$$
 \prod_{v\in S}\prod_{j=1}^d |L_j^{(v)}(x)|_v/\|x\|_v
 \ \le\ H(x)^{-d-\varepsilon}
$$
(where each factor is normalized by the local maximum and
$H=\prod_v\|x\|_v$) lie in finitely many proper subspaces.
We use primitive integer vectors and $|p|_p=p^{-1}$.

Take $h>0$ by symmetry. Set $U=h C_p p^k$, $V'=r b^i$ for the
nearest integer $r$ to $U/b^i$. Both are positive and
$V'/U\to1$ uniformly. They cannot be equal for large $k$ by the
other prime divisor of $b$. Take $S$ to consist of infinity and
primes dividing $p b h C_p$. Use $X,X-Y$ at infinity and $X,Y$
elsewhere, all independent pairs. A violation of (3) gives the
unnormalized product on $(U,V')$ at most
$$
 U|U-V'|\cdot U^{-1} b^{-i}\le2^{-\eta k/2}.
$$
All prime divisors of the gcd are in $S$, so division by the gcd
leaves this product unchanged. On the primitive vector local maximum
norms at finite places are 1, and $H\le 2^{2k}$ for large $k$.
This verifies the theorem with $d=2$, $\varepsilon=\eta/4$.
Finitely many lines cannot accommodate infinitely many such ratios
converging to 1 but unequal to 1. This proves (3).

For $z$ uniform as above, the magnitude of the mean of
$\exp(2\pi i h V/b^i)$ is at most
$1/(2\cdot2^{\lfloor\eta k\rfloor}\|h C_p p^k/b^i\|)$
by the geometric sum and $|\sin\pi x|\ge2\|x\|$. Hence it tends
to zero uniformly in the indicated positions. For each fixed $m$
the distribution of the $m$ digits ending at position $i-1$
therefore approaches uniform, uniformly over those positions.
Indeed the digits are determined by the interval of length $b^{-m}$
containing the fractional part of $V/b^i$. Sandwich each interval
indicator between continuous periodic functions with arbitrarily
small integral gap by linear interpolation at the endpoints.
Uniform trigonometric polynomial approximation of these functions
then gives the assertion by the preceding exponential means.
Here one may use Stone–Weierstrass on the circle: the trigonometric
polynomials contain constants, separate points and are closed
under conjugation.

To pass from local laws to typical words, fix a test word of length
$l$. For a uniform independent $m$-digit string with $m\ge2l$ the
empirical overlapping frequency has mean $b^{-l}$ and variance at
most $2l/(m-l+1)$ by counting overlapping pairs. Its expected absolute
error is at most the square root of this bound. Partition the
bulk interval of digit positions into disjoint $m$-digit blocks,
omitting partial end blocks. The empirical frequency in the full
string differs from the weighted contributions of these blocks
by at most the fraction of uncovered starting positions. This is
at most $(2\delta+\eta)/(\log p+\eta)+l/m+o(1)$, uniformly
in $z$. Using the triangle inequality on the block errors gives
the same bound plus $\sqrt{2l/(m-l+1)}+o(1)$ for the expected
absolute error from $b^{-l}$. No independence between blocks or
between the two integers has been assumed.

### Simultaneous choice and effectiveness

For any finite list of tests on both integers and any positive
tolerance, choose $\eta,\delta$ small, $m$ large, then $t$ large
with the stated last bit, then $k$ large. In the power bases use
the deterministic estimate, and in every other base use the
expected error estimate. Make the sum of expected absolute errors
less than the tolerance. A common $z$ passes every test.

For stage $j$ require all word frequencies for lengths $1$ through
$j$ in bases $2$ through $j+1$ on both integers within $1/j$,
$M$ the odd part of $j!$, $t>j+v_2(s)$, $k>jt$ and the two size
errors $|\log x-k|, |\log Y-k\log3|$ below $k/j$.
All these can be tested by integer arithmetic, raising inequalities
to the $j$th power. Exhaustive enumeration of $(x,t,k)$ by increasing
sum, including the prescribed word and the two seed congruences,
terminates at every stage by the existence proof. This gives computable
sequences. The subspace theorem used above gives no explicit onset
for (3) in this proof. The enumeration does not provide a cutoff
for the orbit of $s$.

## Consequence for combined digit potentials

Consider any finite list of complete deterministic finite automata,
each with a fixed initial state and its own integer radix at least two.
For $x>0$, let $F_i(x)$ be the vector of transition counts in machine
$i$ on the ordinary base-$b_i$ digits read low first, divided by the
digit length. Write $F(x)$ for the list. Fix a continuous real function
$P_0$ on this product of finite probability simplices.

**Corollary.** No potential bounded below on the positive integers,
with
$$
 P(x)=(\log x)P_0(F(x))+o(\log x),
$$
satisfies $P(Tx)\le P(x)+g(x)$ for all sufficiently large integers.
This includes sums of transition weights, maxima and minima of finitely
many such costs, and all continuous nonlinear functions of finitely
many ordinary block frequencies multiplied by the logarithm.

First, in a normal sequence the machine reaches some bottom strongly
connected component in a negligible fraction of the length. Indeed,
there is a single word taking every state into a bottom component:
in turn send the current image of each starting state into a bottom
component, where it then remains. The first occurrence of this word
is at a sublinear position. To verify this last assertion, a prefix
of relative length $c>0$ avoiding the word would give at least
$c-o(1)$ of all length-$m$ windows avoiding it, for fixed $m$.
For a uniform word of length $m$ the avoidance probability tends to
zero, by testing disjoint subwords. Normality for each fixed $m$
rules this out.

On any subsequence reaching a particular bottom component $C$ the
transition frequencies converge to a single vector $f_C$.
Here is a proof not requiring independence of a digit from its
preceding machine state in the given strings. Under uniform independent
digits in radix $b$, the transition matrix on $C$ is the irreducible
stochastic matrix $K$ giving each digit probability $1/b$.
It has a stationary probability $\pi$ by taking a subsequential limit
of Cesàro averages of a row distribution. The kernel of $I-K$
consists of constants by propagation of a maximum along paths.
Thus the left kernel has dimension one and $\pi$ is unique.
For any transition indicator $r(a,d)$, from state $a$ on digit $d$,
put $R(a)=b^{-1}\sum_d r(a,d)$ and $\mu=\pi R$.
There is a solution $(I-K)v=R-\mu$ by orthogonality to the left
kernel. On the random run, the variables
$$
 r(a_j,d_j)-\mu+v(a_{j+1})-v(a_j)
$$
have conditional expectation zero given the preceding digits and
initial state. They are pairwise uncorrelated and bounded, so the
expected absolute difference of the length-$m$ average reward from
$\mu$ is $O(m^{-1/2})$ by telescoping and Cauchy–Schwarz, uniformly
in the initial state in $C$. Taking the maximum of the absolute
differences over finitely many starting states costs at most their
sum. On the given normal strings, this maximum averaged over all
sliding length-$m$ windows converges to the same uniform-word
expectation. Ignore the negligible prefix before entry to $C$.
Averaging the actual window rewards counts each interior transition
$m$ times, with negligible boundary error for fixed $m$. Now let
$m\to\infty$. This proves the assertion coordinate by coordinate.

Among tuples of bottom components attained simultaneously at the
end of the digit readings of some positive integer $s$, choose one
minimizing $P_0$ on the associated vectors $f_C$, with minimum $M$.
There is at least one such tuple by applying the construction to
any starting seed and using the forcing words above. Apply the
construction again with this particular $s$. Since $x$ eventually
agrees with $s$ modulo every fixed integer, every machine begins
with the complete digit string of $s$ in its own radix. Hence
$P(x)=(M+o(1))k$ and $M\ge0$ by boundedness below.
At $Y$ all machines eventually reach bottom components. There are
only finitely many tuples, so passing to subsequences gives
$P(Y)\ge (M\log 3-o(1))k$. This contradicts the required decrease
$P(Y)-P(x)\le -k+o(k)$ since $T$ never decreases a positive integer.

The corollary requires drift on all sufficiently large integers.
The initial seed in its minimization is auxiliary. The separate
construction above applies directly with $s=7$.
