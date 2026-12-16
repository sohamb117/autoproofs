# Sparse transfers conditioned on the orbit digits

This is a quantitative reduction, using the [local integer grouping lemma](local_groups.md). No bound on exceptional degree or height constants in higher abc is assumed in the construction. All logs are binary.

Suppose the shifted orbit from 7 has exactly $(n-1)/3$ odd inputs among its first $n$ inputs, with $\ell=\log n\ge 2^{19}$. This includes a first failure in that range. Then for some $q<.993n/\ell$ there are lists of the same local integer type as in the lemma, including all permutations, such that

* no nonzero homogeneous polynomial of degree at most $D=\lfloor q^{2.066}\rfloor$ in the $q$ positive entries vanishes on all lists,
* after adjoining the negative sum and dividing by the gcd, every list satisfies
$$
 H_*>2^{.0009n} q! R_*^{1.01}.
$$

Compared with the previous exponent 2.039 the cutoff increases, the permitted group count increases slightly and the height margin decreases. The central change is to send a sparse selection of seed copies weighted toward positions that already have a second copy. The cost of describing what remains can then decrease.

## Set-up

With $w_i$ the shifted parity bits and $J$ the last one, put $M_i=2^i3^{J-i}$. As in the earlier argument,
$$
 H=6\cdot3^{J+1}+\sum_{i=0}^J(1+w_i)M_i+2^{J+1}=2^n v,
 \qquad 1\le v<8(3/2)^n .
$$
This is the exact recurrence from 7 with one copy of $3^{J+1}$ expanded geometrically. The constant 1 in each coefficient gives a movable seed copy. Leave the terminal correction at $J$, whose coefficient becomes 4. Keep the initial term in the first group.

Let $a=\log(3/2)$. Cut from right to left whenever the sum of costs $a+w_i$ reaches $W=.925\ell$. The $k$ complete blocks have costs in $[W,W+\log 3)$, lengths between $.583\ell$ and $1.6\ell$, and
$$
 .35n/\ell<k<.993n/\ell
$$
by bounding total cost between $(n-1)/3$ and $.9183n$. Put $B=\lfloor.57\ell\rfloor$. Only the first $B$ positions in a regular block are available to send copies one group left. This leaves its last digit intact.

## Two entropy constraints

Write $h$ for binary entropy and $h_3$ for entropy of a three-part distribution. Let $f$ be the fraction of ones among the $B$ positions. There are numbers $t,z$ in multiples of $.0001$, with $t+z=d=.0218$, $0\le t\le f$, $0\le z\le1-f$, satisfying
$$
 .57\left[f h(t/f)+(1-f)h(z/(1-f))\right]\ge .06625,
$$
$$
 .57\left[h_3(z,1-f-z+t,f-t)+h(d)-a-f\right]\le .074 .
$$
Use the continuous zero convention. The first quantity accounts for choices, the second for extra description cost after subtracting the original tilt cost.

[The integer certificate](check_sparse_masks.py) covers intervals $[i/10000,(i+10)/10000]$ for $i=0,10,\ldots,9990$. For the first bound use the smallest possible populations of each type separately since $x h(y/x)$ increases in $x$ for fixed $y$. For the second, the derivative in $f$ inside the brackets is $\log((1-f-z+t)/(f-t))-1$. Thus clamp $t+(1-z)/3$ to the interval and evaluate there. The checker uses entropy times population, computed as $N\log N-\sum n_i\log n_i$. For $S=10^{10}$ its integer lower estimate for $S\log N$ is within 11 units. Indeed after normalization to $[1,2)$ the 34 successive squarings truncate at 128 fractional bits. In log units each step loses at most $2^{-126}$ before undoing its factor of two. The accumulated loss on the original log is at most $2^{-126}$, plus the final tail below $2^{-34}$ and integer rounding after scaling. Zero counts give zero contribution.

## From entropy to coefficients

Send exactly $\lfloor tB\rfloor$ copies at ones and $\lfloor zB\rfloor$ at zeros. The count of choices is the product of the two ordinary binomial coefficients. It exceeds
$$
 A=\lfloor 2^{.06608\ell}\rfloor .
$$
Indeed $\log\binom Nk\ge N h(k/N)-\log(N+1)$ by the binomial mode. Rounding down either count loses at most $\log(eB)$ in its entropy times population by binary entropy continuity, with $e$ Euler's number. The floor in $B$ loses at most one bit. Hence the loss is at most $1+4\log(e\ell)<.00017\ell$ throughout the stated range.

For a regular group with no incoming copies or regular incoming copies, record its length, terminal flag and the number of original ones in the first $B$ places. Its coefficient after stripping powers of 2 and 3 is specified by

1. the residual ternary string on those places,
2. the binary digits on the rest of its block,
3. the incoming mask on the following $B$ places, padded by zeros if needed.

The first string has fractions $z,1-f-z+t,f-t$ up to rounding. Each fraction changes by at most $1/B$ because the middle error is the difference of two rounding errors. Hence the log of the multinomial count is at most $B h_3+3\log(eB)$ using the entropy upper bound and continuity of $-x\log x$ at this scale. The second string costs at most $W+\log 3-B(a+f)$ bits by its Bernoulli probability at parameter $1/3$. The incoming mask has weight at most $dB$, so there are at most $2^{Bh(d)}$ possibilities by the binomial entropy bound. For fixed length, flag and original count the combined log count is thus at most
$$
 W+.074\ell+\log 3+3\log(eB)<.9992\ell.
$$
Here the bracket in the second entropy constraint can be replaced by its positive part. The number of dictionary coefficients is bounded by $8\ell^2 2^{.9992\ell}$ allowing the recorded side information.

## Closing the budget

Use $R=\lceil\sqrt{2k^{2.066}/A}\rceil$ and $q=k-12R+1$. Then
$$
 R/k\le 1/k+2\cdot2^{-.00004\ell}<1.1\cdot10^{-6}.
$$
At a fixed suffix build group $j$ for index $r_j$, where $\sum_{j=2}^q j r_j\le D$. For the first $k-15R$ decisions from the right use regular choices for $r_j<A$. Larger indices take four complete blocks and permit any subset among the first $\lceil2.08\ell\rceil$ seed copies. This leaves the last digit untouched and gives more than $D+A+1$ values by the first differing bit at 2. Discard collisions with the regular values. If there are $s$ such large choices, then $As^2/2\le D$, so $s\le R$. Finish with $3R$ groups of four or five complete blocks, using exactly the remaining $15R-3s$ blocks and the large choice rule. The first entry takes the remainder, initial term and incoming copies.

At every fixed suffix the last occupied digit of the current group is fixed and has coefficient 1, 2 or 4. Thus candidates share a 3-adic valuation strictly below those still to the left. The first entry exceeds half of $H$. These are the hypotheses of [section 1 of the interpolation proof](local_groups.md), so the full family with permutations escapes degree $D$. Every span is below $11\ell$.

As in section 4 there, after stripping 2 and 3 the individual coefficients cost at most $18\ell$ bits. At most $8R+1$ entries lie outside the dictionary. The common gcd $g$ is prime to 3 by the last digit and saves $\log g$ on the first entry after removing its power of 3. Hence
$$
 \log R_*\le\log v-\log g+3+18\ell(8R+1+8\ell^2 2^{.9992\ell})
 <\log v-\log g+.0002n .
$$
The dictionary term divided by $n$ is bounded by $144\ell^3 2^{-.0008\ell}$, decreasing from below $10^{-100}$. Finally $\log H_*=n+\log v-\log g$ and $\log(q!)\le q\ell<.993 n$. The margin is at least $(1-.00585-.000202-.993)n-.03>.0009n$.

A matching upper bound outside a polynomial of degree at most $D$ on these restricted lists would rule out first failures in this range. The [reported higher abc statement](https://math.mit.edu/~drew/abc/index.html) does not specify those rates. The construction also leaves all smaller horizons to be handled.
