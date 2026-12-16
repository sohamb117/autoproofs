# Moving every boundary in the higher abc reduction

This is a conditional reduction for review. It improves the exceptional degree in [pulses.md](pulses.md) at large horizons. The [SharpHigherABC statement checked at MIT](https://math.mit.edu/~drew/abc/index.html) does not supply the uniform parameters needed here. I have not audited the external proof.

Suppose a first failure of the shifted seed 7 occurs at $n$, with $l=\log_2 n\ge4096$. Then for a single $q\le .978n/l$ there are positive integer lists of length $q$ such that

* no nonzero homogeneous polynomial of degree $\le q^{1.021}$ vanishes on all the lists,
* on adjoining the negative sum and taking primitive representatives, every list satisfies
$$
 H_* > 2^{.01n} q! R_*^{1.01}.
$$

Here $R_*$ is the radical of the product, $H_*$ the maximum absolute value. Permutations of the positive entries are included. The improvement comes from varying the seed share itself. Subtracting paired orbits on the right edge in [shifted_pairs.md](shifted_pairs.md) would give just the same digit equation every time, since the difference trajectory is identical at every step. Instead we vary its decomposition.

## A chain interpolation lemma

Start with $q$ entries, total $H>0$. Independently move one of $K_i$ distinct amounts from coordinate $i$ to $i+1$ for $1\le i<q$. Assume all entries are distinct within each resulting list, and coordinate 1 always exceeds coordinate 2. Include all permutations. The least degree of a nonzero homogeneous relation is at least
$$
 \min_{1\le i<q}(i+1)K_i.
$$
Indeed a relation of minimal degree is symmetric. Otherwise subtract a transposed copy and divide by the difference of those coordinates, obtaining a nonzero relation of smaller degree by distinctness.

Suppose its degree is below the indicated minimum. Fix moves from edge $j$ onwards. We prove inductively that the first $j$ coordinates may be replaced arbitrarily subject to their fixed sum while retaining vanishing. For $j=1$ this is given. For $j\ge2$ each choice on edge $j-1$ prescribes a different last value $c$ among these $j$ entries, and by induction the polynomial vanishes on that slice. By symmetry it vanishes on every slice $x_i=c$ for $1\le i\le j$. In the polynomial ring on the sum hyperplane these give $jK_{j-1}$ distinct linear factors. For $j=2$ the values of coordinate 2 are strictly below half the two-entry sum, preventing coincidences. For $j\ge3$ different coordinate directions are nonproportional on the hyperplane. Hence the restriction is identically zero by degree. At $j=q$ homogeneity and $H\ne0$ give a contradiction.

## Construction

Use $w_i=T^i(7)\bmod2$, $T(d)=\lceil3d/2\rceil$. There are $(n-1)/3$ ones. With $J$ the last one, $D_i=2^i3^{J-i}$, iteration gives
$$
 H=7\cdot3^{J+1}+\sum_{i=0}^J w_i D_i=2^n v,\qquad
 1\le v<8(3/2)^n.
$$
Indeed multiply by $3^{n-1-J}$ to recover $2^nT^n(7)$, and bound the digit sum by the geometric series. Logs below are binary.

Put $a=\log(3/2)$, $b=\log 3$. Give each digit cost $a+w_i$. Starting at 0, cut immediately after reaching $.94l$ and repeat without skipping zeros, retaining any final nonempty remainder. Let the block starts be $s_1=0,\dots,s_{q-1}$ and put $s_q=J+1$. Keep the seed as coordinate 1 and each block sum as the next coordinate. Even a block of all zeros will become positive. Since the total cost is between $(n-1)/3$ and $.9183n$, and each block costs below $.94l+b$,
$$
 .3n/l<q\le .9183n/(.94l)+2<.978n/l.
$$

Let $B=2^{\lceil1.2l\rceil}$, $m=\lceil .001 n/l\rceil$. At edge $i$ move $t_iD_{s_i}/B$ to the right, with $t_i$ drawn independently from the first $K_i$ integers congruent to 3 modulo 6 in $[B/8,B/4]$, where
$$
 K_i=\begin{cases} \lceil n^{1.03}\rceil & i\le m,\\
 \lfloor 2^{.025l}\rfloor & i>m .
 \end{cases}
$$
There is ample room since $B/8>6\lceil n^{1.03}\rceil+6$. Clear $B$ globally. Each block except the last has length at least $.94l/b$, so its incoming move exceeds its outgoing move even on a block of all zeros. The last block receives a positive move. The seed remains larger than any block by the geometric series bound.

The cleared block entries have distinct 2-adic valuations $s_i$ because the incoming coefficient is odd and $B$ is even. The last block is prime to 3 since its last digit is 1 and $3\mid t_{q-1}$. Thus the common gcd is at most $21B$ by the cleared seed $(21B-t_1)3^J$. This gives $\log H_*\ge n+\log v-\log 21$.

For $i\le m$ we have $(i+1)K_i\ge2n^{1.03}>q^{1.021}$. For later edges $(i+1)K_i\ge .0005(n/l)2^{.025l}>q^{1.021}$ by $2^{.004l}>2000$. Apply the lemma before primitive reduction, which preserves homogeneous vanishing.

## Radical

Write $t_q=0$. After stripping powers of 2 and 3 a block of length $d=s_{i+1}-s_i<2l$ contributes at most the prime factors of
$$
 C=B\sum_{j=0}^{d-1}w_{s_i+j}2^j3^{d-j}+t_i3^d-t_{i+1}2^d .
$$
At the final block we multiplied by an extra 3. Since $d\le(.94l+b)/a$, we have $0<C<4B3^d<2^{4l}$. The first $m$ blocks thus cost at most $4lm$ bits in total. For the remaining completed blocks the incoming and outgoing labels have at most $2^{.05l}$ joint choices. To count words, sample independent bits with probabilities $2^{-a}=2/3$ for zero and $2^{-a-1}=1/3$ for one, precisely the critical tilt. The probability of each prefix is $2^{-\mathrm{cost}}$. Along any sample path at most three prefixes have cost in $[.94l,.94l+b)$ because increments are at least $a$. Therefore completed blocks use at most $3\cdot 2^{.94l+b}$ words. Charge the final block separately at $4l$. The resulting dictionary costs at most $36l 2^{.99l}<.0001n$ by checking $l=4096$ and monotonicity.

Including the seed, 2 and 3, and the negative sum, this gives
$$
 \log R_*\le\log v+\log(126B)+4l(m+1)+.0001n<\log v+.0042n.
$$
Finally $\log(q!)\le ql\le .978n$, $\log v<.585n+3$, and $.978+1.01\cdot .0042+.006<.99$, proving the claim.

[Small exact checks](check_chain.py) compute symmetric evaluation ranks modulo 1000003. They test the lemma on illustrative lists, not the hypothetical failure. The general theorem still needs a bound on degree and height constants as dimension grows. The argument says nothing about the truth of such a bound for unrestricted tuples.

## Why a universal height bound of this size fails

The same lemma proves an obstruction for unrestricted tuples. For all sufficiently large $q$ and **any** proposed positive constant $C_q$, a family can escape every nonzero homogeneous polynomial of degree at most $.1q^2$ while satisfying $H_*> C_q R_*^{1.01}$ everywhere. This obstruction leaves the reported theorem intact because it allows higher exceptional degree.

Start with $(1,0,\ldots,0)$, take $A=2^L$ with $L$ arbitrarily large after fixing $q$, and transfer $t_i A^{-i}$ across edge $i$. Let $t_i$ run independently over the powers $3^j$ with $0\le j<K_i$, with $K_i=q^2$ for $i\le m=\lceil q/2\rceil$ and $K_i=\lceil q/5\rceil$ otherwise. The lemma applies since $(m+1)\cdot (q/5)>.1q^2$. For large $L$ the entries are strictly decreasing and positive. Clear $A^{q-1}$ and append the negative sum. The last positive entry is odd, so the gcd is one and the height is $A^{q-1}$.

Apart from powers of two and three the radical uses $A-t_1$, the coefficients $At_i-t_{i+1}$ for $1\le i\le q-2$, and $t_{q-1}$. For $i>m$, write $At_i-t_{i+1}=3^j(A-3^d)$ where $d$ is the difference of exponents. After removing powers of three the numerator depends only on $d$, so there are at most $2\lceil q/5\rceil-1$ possibilities, each at most $2^{L+O_q(1)}$. Thus
$$
 \log R_*\le (m+2\lceil q/5\rceil)L+O_q(1).
$$
The coefficient of $L$ is below $.91q$ for sufficiently large $q$. Letting $L$ grow proves the obstruction. Thus the exceptional polynomial degree in the unrestricted statement at exponent 1.01 must exceed $.1q^2$ for sufficiently large $q$.

The unbounded free spacing $L$ and the empty interior of the starting list are absent from the Antihydra construction. Any successful application with the above degree budget needs to exploit additional restrictions.
