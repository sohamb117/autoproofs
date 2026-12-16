# Consecutive whole terms and a shared budget for moving cuts

Research proof for review. This is an elementary reduction inspired by the [SharpHigherABC formulation, lines 378–392](https://math.mit.edu/~drew/abc/index.html). That statement gives no matching bounds on degree and height constants. The construction uses no GRH input or fractional transfers.

## Result

Let $T(x)=\lceil3x/2\rceil$, $d_i=T^i(7)$, $w_i=d_i\bmod 2$. Suppose the first $n$ digits contain at most $n/3$ ones, all shorter prefixes have at least one-third ones, and $l=\log_2 n\ge4096$. This includes a first failure in this range. Write $y_i=d_i-1$. Then
$$
 2y_{i+1}=3y_i+1+w_i,\qquad
 6\cdot3^n+\sum_{i=0}^{n-1}(1+w_i)2^i3^{n-1-i}=2^n y_n=H.
$$
This change of origin makes every position a positive indivisible term, including a zero of the original word. It changes the endpoint. The result does not assert the same degree for the sparse expansion with coefficients 0 and 1.

For a single $q<.854n/l$, form positive lists by partitioning this ordered sequence (seed term first) into $q$ consecutive nonempty groups, summing within each group and permuting. Append $-H$ and divide the entire list by its gcd. Let $H_*,R_*$ denote the resulting height and radical of the product. There is a subfamily satisfying both properties below.

* Every list has $H_*>2^{.009n}q!R_*^{1.01}$.
* For every nonzero homogeneous polynomial of degree at most $D=\lfloor .159 n\rfloor$ in the $q$ positive coordinates, some list escapes its zero set.

This improves the whole-term construction of [three_splits.md](three_splits.md) in degree and needs only consecutive cuts. It uses a different expansion. The degree is linear in $n$, which is smaller asymptotically than the superlinear-in-$q$ degree available with rational transfers in [chain.md](chain.md). For consecutive cuts there is an absolute limit to the improvement without permutations. The first entry has at most $n+2-q$ possible values, so multiplying the corresponding linear factors after homogenizing with the total gives a relation of that degree on the unpermuted family.

## 1. Weighted interpolation

For $j=q,q-1,\ldots,2$ peel off the rightmost group of a remaining prefix. Given the previous choices, its length in digits is a positive base length plus $r_j$. The base may depend on the suffix but is fixed before choosing $r_j$. Permit all nonnegative integer vectors with
$$
 \sum_{j=2}^q j r_j\le D.
$$
The final group on the left contains the seed and all remaining digits. Suppose these choices always fit. Include every permutation.

**Lemma.** No nonzero homogeneous relation of degree at most $D$ holds on this family.

First, the 3-adic valuation of a digit group ending just before position $e$ is $n-e$, since its last coefficient is 1 or 2. The initial group has the same valuation formula if it contains any digits and has valuation $n+1$ otherwise. Therefore the entries are distinct. A homogeneous relation of minimum degree would be symmetric, since subtracting a transposed copy and dividing by the coordinate difference would otherwise give a nonzero relation of lower degree. On the hyperplane of fixed total the symmetric relation is still a nonzero polynomial by homogeneity.

Induct on the number $j$ of remaining entries with fixed total and budget $B$. A symmetric polynomial of degree at most $B$ vanishing on all choices and their permutations must be zero on this hyperplane. This is immediate at $j=1$. At $j\ge2$ process $r_j=t$ in increasing order. The prescribed rightmost entry $c_t$ strictly increases. Suppose we have already divided out
$$
 \prod_{s<t}\prod_{i=1}^j(x_i-c_s).
$$
None of these factors vanishes on a later configuration before permutation. The last group has the same 3-adic valuation as every previous candidate but a different value, and all earlier groups have strictly higher valuations. The quotient is symmetric of degree at most $B-jt$ on the hyperplane. Restricting to $x_j=c_t$ leaves the full induction family with this budget, hence the restriction vanishes identically. Symmetry gives each factor $x_i-c_t$. The $j$ factors are pairwise nonassociate for $j\ge3$ in the polynomial ring on the hyperplane. At $j=2$ every $c_t$ is below half the total since the seed exceeds the sum of all digit terms. Thus the two factors are distinct there too. Dividing their product lowers degree by $j$. After $\lfloor B/j\rfloor+1$ stages a nonzero polynomial is impossible. This proves the lemma.

The weighted indices are the same indices that count symmetric monomials in elementary symmetric functions of degrees 2 through $q$ after fixing the total. Thus the number of unpermuted configurations is exactly the dimension needed for the symmetric test.

## 2. Choosing the base lengths

All logs below are binary. Put $a=\log(3/2)$, $b=\log 3$, $h=a+1/3<.9183$. Assign each digit cost $a+w_i$, corresponding to the probabilities $2/3,1/3$. Reserve $R=\lceil.08 n\rceil$ digits on the left. Write $C$ for the cost of the suffix starting at $R$. By the two parity hypotheses,
$$
 C\le h(n-R).
$$
Take $W=.99l$, $m=\lceil\sqrt n\rceil$, and
$$
 k=\lfloor C/(W+b)\rfloor,\qquad q=m+k<.854n/l.
$$
For $j>m$, read backwards from the current end until reaching cost at least $W$, then add $r_j$ more digits on the left. For $2\le j\le m$ simply take $1+r_j$ digits. Leave the rest with the seed.

The first $k$ removals cost between $kW$ and $k(W+b)+bD/(m+1)$. For formal feasibility one can extend the digit string to the left by zeros before applying these bounds. Since every digit costs at least $a$, the length $P$ left after these removals satisfies
$$
 R-\frac{bD}{a(m+1)}\le P\le R+\frac{kb+W+b}{a}<.0807n .
$$
For the last inequality use $k\le n/l$, $a>.5849$, $b<1.585$ and $l\ge4096$. The lower bound exceeds $.0795n+m$ since $m=\lceil\sqrt n\rceil$. The remaining removals use at most $m-1+D/2$ digits, so all choices fit without the extension.

## 3. Paying for prime factors

For a group of $u$ digits strip its starting power of two and ending power of three. The coefficient left is below $2\cdot3^u$ by the geometric sum. For the seed group containing $s$ digits, stripping just $3^{n-s}$ leaves $A<8\cdot3^s$. If $g$ is the common gcd, then $3\nmid g$ by the last digit. Thus $g\mid A$, and after normalization the seed coefficient costs at most $3+bs-\log g$ bits. A separate bound on the 2-adic valuation of an interior block is unnecessary. Carries there can be large.

For the first $m$ entries, covering $P$ digits in all, the cost apart from 2 and 3 is therefore at most
$$
 bP+m+2-\log g.
$$
Among the $k$ entries on the right at most $D/(m+1)$ have $r_j>0$. Their total length is at most $(W/a+2)D/(m+1)$ and their radical costs at most $(1+b(W/a+2))D/(m+1)$ bits.

All remaining groups use the same dictionary of words with cost in $[W,W+b)$. Under the indicated independent probabilities each such word has probability greater than $2^{-W-b}$. On any path at most three prefixes have cost in this interval since each increment is at least $a$. The dictionary therefore has at most $3\cdot2^{W+b}$ words, each length at most $W/a+1$. Its total log radical is at most
$$
 9\cdot2^W (1+b(W/a+1))<30l2^{.99l}<10^{-6}n.
$$
The last estimate follows at $l=4096$ and by monotonicity thereafter.

Include 2, 3 and the negative term. Since $0<y_n<8(3/2)^n$, we have
$$
 \log R_*\le\log y_n+bP-\log g+.000002n,
 \qquad \log H_*=n+\log y_n-\log g.
$$
The negligible terms here follow for instance from $l/\sqrt n<10^{-9}$. The net gcd contribution in the height difference is $+.01\log g$. Using $\log(q!)\le ql<.854n$ gives
$$
 \log H_*-1.01\log R_*-\log(q!)
 > n(1-.854-.00585-1.01(1.585\cdot .0807+.000002))-.03>.009n .
$$
This completes the construction.

## 4. The missing inequality

For each such $n,q$, it would suffice to give one nonzero homogeneous polynomial of degree at most $D$ whose complement satisfies $H_*\le 2^{.009n}q!R_*^{1.01}$ on the relevant lists. One must independently prove this bound using the restrictions. The [smooth lifting obstruction](smooth_chain.md) uses transfers absent here, and the [unrestricted quadratic degree obstruction](chain.md) rules out deducing such a bound on arbitrary tuples merely by choosing an exceptional polynomial of this degree. The finite range below $2^{4096}$ is also outside this result.

[Finite checks](check_whole.py) cover nine evaluation matrices for three word types at each of three sizes, testing the symmetric restriction over a prime field. They also test the shifted identity and gcd divisibility on four seeds and 8,064 pairs of cuts. Small examples use illustrative thresholds. They do not check the large-horizon hypothesis or prove survival.
