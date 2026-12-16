# GRH obstruction with three movable seed copies and integer coefficients

This argument is conditional on Dirichlet GRH, as in the [reported OpenAI statement](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L140-L196). I have not audited the external proof. It gives a test of how much of the local higher-abc reduction can be generalized. All logarithms are binary except in asymptotic estimates where the base does not matter.

## Result

At **every sufficiently large horizon** $n$ on the orbit from 7, let $J$ be the last odd input position before $n$, starting at 0. Let $w_i$ denote the parities and $M_i=2^i3^{J-i}$. Use the same exact endpoint as in [the one-copy proposal](sparse_masks.md), now expanding three of the seven copies in the seed:
$$
 H=7\cdot3^{J+1}+\sum_{i=0}^J w_i M_i
 =4\cdot3^{J+1}+\sum_{i=0}^J (3+w_i)M_i+3\cdot2^{J+1}=2^n v .
$$
Here $1\le v<8(3/2)^n$ by iterating the shifted recurrence and stripping the trailing threes. The terminal coefficient becomes 10. As $2^n\le H<8\cdot3^{J+1}$, $J>.60n$ for large $n$.

There is a $q$ with $.11n/\log n<q<.186n/\log n$ and a family of partitions of these terms into $q$ positive integer entries, with all permutations, such that

* the groups initially cover consecutive blocks, and only seed copies move, at most one group left. Every group spans fewer than $11\log n$ positions. There are no fractional transfers.
* Every nonzero homogeneous polynomial of degree at most $\lfloor q^{8.3}\rfloor$ in the positive entries is nonzero somewhere in the family.
* Appending $-H$ and dividing by the gcd gives height and radical satisfying
$$
 H_*>2^{.80n} q! R_*^{1.01}
$$
for every list.

No digit-count condition enters. In particular the unrestricted three-copy generalization of the proposed height estimate fails even on the fixed orbit, and even if the exceptional polynomial can depend on $n$. This does not refute the one-copy test or the reported higher abc statement.

## 1. Almost all classes have many smooth representatives

Put $d=\lfloor5.4\log n\rfloor$, $m=3^d$, $Q=3m$. Uniformly for $1\le b\le3$, all but $m^{o(1)}$ unit classes modulo $Q$ have at least $m^{.99}$ distinct representatives in
$$
 [b m^2,(b+.01)m^2]
$$
with prime factors below $n^{.96}$.

Take $P=(b m^2)^{1/18}$ and form products of 18 independently chosen uniform primes in $[P,1.0001P]$. This fits the interval since $3(1.0001^{18}-1)<.01$. Here $P=n^{.9509775\ldots+o(1)}$ by $5.4\log 3/9$, so the prime bound holds. The prime number theorem gives $P^{1+o(1)}$ choices per factor. The [standard GRH explicit-formula estimate for nonprincipal characters](https://kokunoyumeto.github.io/open-math-courses-public/courses/NT-DIRL/NT-DIRL-08.html) gives $\sum_{k\le x}\Lambda(k)\chi(k)\ll \sqrt x\log^2(Qx)$. Removing prime powers and partial summation bound the normalized single-prime character expectation by $P^{-1/2+o(1)}$. Imprimitive characters cause no change since the primes are larger than 3.

For the product law $\mu$ on units every nonprincipal expectation is thus at most $m^{-1+o(1)}$. Parseval with $F=\varphi(Q)$ gives
$$
 \sum_{u\in(\mathbb Z/Q)^*}|\mu(u)-1/F|^2\le m^{-2+o(1)} .
$$
Each class below $1/(2F)$ contributes $\gg m^{-2}$. Outside these exceptions the mass per individual integer is at most $18!/P^{18+o(1)}=m^{-2+o(1)}$ by unique factorization. This proves the claim. We only need the estimate separately for each block, with its own bad classes.

## 2. Three copies give a consecutive interval

For $h\ge2$, sums $\sum_{i<h} e_i2^i3^{h-1-i}$ with $0\le e_i\le3$ integral include every integer in
$$
 [L_h,U_h],\qquad L_h=3^h-7\cdot2^{h-2},\qquad U_h=3(3^h-2^h)-L_h.
$$
For $h=2$ they include $[2,13]$. From length $h$ to $h+1$ double the previous sums and add $e\cdot3^h$ for $e=0,1,2,3$. Within each parity the two progressions meet since $U_h-L_h=3^h+2^{h-1}$. Intersecting their ranges between parities yields precisely the claimed guaranteed interval by the endpoint recursion. Thus for large $d$ we can transfer every integer in $I=[1.25m,1.75m]$ in block units. We can also transfer $3u\in I$ with the last position untouched, by using the length $d-1$ interval on $u$.

## 3. Choosing from right to left

Take $q=\lceil(J+1)/d\rceil$ with all blocks of length $d$ except the first of length between 1 and $d$. The bounds on $q$ follow from those on $J$. Give the first group the initial term. Let $s_j$ be the start of block $j$, numbered $1,\ldots,q$. For $j\ge2$ use units $2^{s_j}3^{J-s_j-d+1}$ and call the original coefficient $A_j$. For $2\le j<q$,
$$
 3(m-2^d)\le A_j\le4(m-2^d).
$$
Write $T_j\in I$ for what is sent left in these units, choosing a fixed representation for each transfer. After receiving from the right, each interior coefficient in units $2^{s_j}3^{J-s_j-2d+1}$ is
$$
 C_j=m(A_j-T_j)+2^d T_{j+1}.
$$

For $2\le j\le q-2$ use the smooth interval from section 1 with $b_j=A_j/m-1.5$. These parameters belong to $[1,3]$ eventually. We want $T_j\equiv1\pmod3$, so the desired residue of $C_j$ modulo $3m$ is
$$
 m(A_j-1)+2^d T_{j+1}.
$$
For each $j$ call an incoming transfer in $I$ good for $j$ if it is a unit at 3 and its displayed residue has at least $m^{.99}$ smooth representatives. Among units in $I$ at most $m^{o(1)}$ are bad since multiplication by $2^d$ is invertible modulo $3m$ and $I$ is shorter than $3m$.

Choose $T_q=3u\in I$ with $3\nmid u$, leaving the terminal position untouched. Choose $T_{q-1}\equiv1\pmod3$ in $I$ good for $q-2$. Both steps have $\gg m$ choices. Leave the final two coefficients unrestricted in prime factors. Now at $j=q-2,\ldots,2$ the incoming transfer is good. Every smooth representative $C_j$ gives a distinct integer
$$
 T_j=A_j+(2^d T_{j+1}-C_j)/m\equiv1\pmod3.
$$
In units of $m$ this is between $1.49$ and $1.5+1.75(2/3)^d$, inside $I/m$. When $j>2$ discard the $m^{o(1)}$ choices bad for $j-1$. At least $m^{.98}$ choices remain at every stage, uniformly in the suffix. No simultaneous estimate over all suffixes is needed.

## 4. Interpolation and height

All entries are positive, and the first entry exceeds half of $H$ from its initial term alone. At any fixed suffix distinct transfers give distinct current entries. The last entry has 3-adic order zero by its terminal digit 10. The penultimate entry has order one from $T_q$, and all preceding entries to its left have order at least $d$. Each remaining interior entry has order $J-s_j-2d+1$ from the incoming unit, strictly below the possible orders farther left. This also holds at $j=2$ since the first entry ends no later than the end of block 2.

As $m\ge n^{8.55}$ eventually, $m^{.98}>q^{8.3}+1$. Even ordinary polynomial interpolation in the last $q-1$ coordinates works without permutations. On $\sum x_i=H$ eliminate $x_1$. For fixed $x_q,\ldots,x_3$ the polynomial vanishes at more than its degree many $x_2$, so each coefficient vanishes. Continue through $x_q$. A homogeneous polynomial identically zero on this nonzero-total hyperplane is zero by scaling.

Only the first and final two entries cost individual coefficients, each $O(\log n)$ bits after stripping 2 and 3 by the span bound $2d$. The gcd $g$ divides the first entry and is prime to 3 because of the last entry. The first entry after stripping its terminal power of 3 is at most $8\cdot3^{2d}$, so $\log g=O(\log n)$. The remaining coefficients together cost at most $n^{.96}\log n=o(n)$ bits in radical. Therefore
$$
 \log H_*=n+\log v-O(\log n),\quad
 \log R_*\le\log v+o(n),\quad \log(q!)<.186 n .
$$
The difference $\log H_*-1.01\log R_*-\log(q!)$ is at least $(1-.00585-.186-o(1))n>.80n$.

[Small integer checks](check_smooth_local.py) exercise the transfer interval, the actual orbit identities and the valuation comparisons. They do not verify GRH or supply a numerical asymptotic threshold.
