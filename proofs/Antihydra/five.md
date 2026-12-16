# Recovering the critical tilt with shifted quadratic signs

This replaces the single unshifted prime in [the stopping test](prime_exit.md) by multiple rows at a fixed prime power or a short list of primes. It gives exact identities for finite horizons with no conjectural input. It does not bound the critical moment for the infinite orbit.

## Permitted multipliers

Write $T(x)=\lceil3x/2\rceil$, $d_i=T^i(7)$, $a=2/3$, $L_i=a^i d_i$. Fix a horizon $h$. Use only multipliers $b=1+2^h z$ for integers $z\ge0$. Then
$$
 a^iT^i(7b)=L_i+7\cdot 2^h z\qquad(0\le i\le h).
$$
This follows by induction because the difference at time $i<h$ is divisible by 2. Thus these multipliers share the entire tested word. In particular the procedure does not infer any bound for multiplier 3.

Take $q=p^k$ with $p>3$ prime and $p\equiv3,5\pmod8$, so 2 is a nonsquare and $p\ne7$. Use the sign bit $f(x)$ on residues modulo $q$ given by zero at 0 and otherwise 1 if the first nonzero base-$p$ digit is a nonsquare modulo $p$, 0 if it is a square. For each $0\le z<q$ use a row with entries
$$
 f(a^{i+1}T^{i+1}(7b))-f(a^iT^i(7b))\pmod2,\quad 0\le i<h.
$$
When $p=5$, the powers of $a$ may be dropped since $a$ is square modulo 5. Rational inputs use modular inverses.

## Exact rank for all prefixes, including collisions

For $n\le h$ the binary rank on the first $n$ columns is
$$
 R_q(n)=\#\{L_i\bmod q:0\le i\le n\}-1.
$$
In fact the matrix has the same column relations as the incidence columns $e_{L_{i+1}}+e_{L_i}$ indexed by residues. The statement continues to hold on stacking different moduli, replacing each row block by its incidence matrix.

To prove this, let $F=\sum_{x\bmod q} f(x)X^x$ in $\mathbb F_2[X]/(X^q-1)$. Squaring doubles the exponents, and multiplication by 2 toggles every nonzero residue's sign bit. Thus
$$
 F^2+F=1+\sum_{x\bmod q}X^x.
$$
On vectors of even coefficient sum the right side acts by the identity. Convolution by $F$ therefore has left inverse $1+F$ on that space. Up to reflection and row permutation, the sign columns are exactly this convolution applied to incidence columns since $7\cdot2^h$ is a unit. Those columns span all even vectors on the visited residues by telescoping along the walk. This proves the rank formula.

Choose a uniform independent binary coefficient for each row and add the rows. The probability that the first $n$ resulting bits vanish is exactly $2^{-R_q(n)}$, also for stacked rank. This randomization uses a subset of the shifts, not a single randomly chosen multiplier. Each actual even step contributes a zero column. Consequently the probability always dominates $2^{-E_n}$, where $E_n$ counts odd inputs before $n$. If $5^k\ge3^h$, equality holds simultaneously for every prefix at this one prime. Indeed for $i<j$
$$
 L_j-L_i=2^i3^{-j}D_{ij},\qquad
 D_{ij}=\sum_{v=i}^{j-1} (d_v\bmod 2)2^{v-i}3^{j-1-v}<3^{j-i}.
$$
Distinct rational endpoints then remain distinct. The resulting weighted probabilities $2^{n/3-R_q(n)}$ recover exactly the proposed normalized critical tilt.

## A quadratic prime range by combining rows

There is an alternative with polynomially bounded shifts $z$. For each fixed $C>(\ln 3)/2$, stacking all eligible primes $p\le Ch^2$ with $k=1$ recovers $E_n$ for every $n\le h$ once $h$ is sufficiently large. This improves the cubic single-prime range in [the occupancy argument](radical_balance.md) for a different statistic.

Take a nonzero selection of moving edges on the rational path $L_0,\dots,L_h$. Its boundary is a nonempty set of distinct vertices, since successive moves are strictly increasing. Give each vertex its first occurrence time. If the selection is dependent after reduction for every prime, each boundary vertex collides with some other boundary vertex for every such prime. Choose the median boundary time $i$. For the set $S$ of boundary times,
$$
 \sum_{j\in S}|j-i|\le\sum_{j=0}^h |j-\lfloor h/2\rfloor|\le (h+1)^2/4.
$$
Here the median minimizes the sum on $S$. The product of the eligible primes must divide the product of the nonzero $D$ values between this vertex and all others. Its logarithm is thus at most $(\ln3)(h+1)^2/4$. But the [prime number theorem for fixed progressions](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf) gives $(C/2+o(1))h^2$, a contradiction. In particular for $C=1$ all shifts are at most $h^2$ eventually. A finite test is simply that the log sum exceed the displayed bound.

A shorter list suffices when $C>\ln3$. For any one of the at most $h+1$ rational vertices, the sum of its distances to all the others is at most $h(h+1)/2$. A prime drawn with log weights therefore fails to isolate that vertex with probability at most $(\ln3)/C+o(1)$. By a union bound, $O_C(\log h)$ independent draws suffice with probability tending to one. Isolation of each vertex in some block excludes every nonempty boundary.

## Checks and limitation

Run [check_five.py](check_five.py). For the shifted seed 7 at $h=800$ the ranks for successive stacks of primes 101, 107, 109, 131 are 99, 202, 306, 399. The last equals the actual count. At $h=10^6$ the rank modulo $5^8$ first fails the survival test at 680440, although the orbit survives. Modulo $5^9$ every prefix passes and the final rank is 440856. Modulo $5^{16}$ one dimension is still lost and $5^{17}$ recovers all 499501 dimensions. Monotonicity under lifting shows 9 and 17 are the minimal exponents for the two tasks at this horizon. The large checks use the incidence identity. Small checks independently build all rows from shifted integer orbits.

The exact rank reduction removes the need to prove global independence of unshifted squareclasses. It leaves the question of how fast new vertices are visited. A rank upper bound below the threshold at low precision cannot by itself certify failure.
