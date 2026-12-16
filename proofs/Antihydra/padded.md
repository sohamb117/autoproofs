# What the height bound loses at the first mismatched bit

This is an integer certificate against the unrestricted proposal at the end of [pulses.md](pulses.md). It leaves the implication for genuine first failures intact. All logs are binary. No reported advance in abc or GRH is needed for this obstruction.

## Tests at one million

Let $n=10^6$, $J=n-4$. Use the actual shifted parity digits from 7, $2d_{i+1}=3d_i+w_i$ and $w_i=d_i\bmod2$. In each example copy the true word through a specified number of ones, stop copying, and complete the word artificially. Always put a one at $J$ followed by three zeros. Use zero-based indices and the exact sum
$$
 H=7\cdot3^{J+1}+\sum_{i=0}^J w_i 2^i3^{J-i}.
$$
Apply the three-way shared-position grouping of the preceding note. Write $M=\log H_*-1.01\log R_*-\log(q!/32^q)$, where star denotes primitive normalization. Each lower bound below holds simultaneously over all choices of splits and permutations.

| Word | Cost cutoff $L$ | Ones | First negative prefix length | $v_2(H)$ | $q$ | $M$ exceeds |
|---|---:|---:|---:|---:|---:|---:|
| A | 12.3584 | 135,001 | 405,001 | 270,508 | 27,563 | 5,773 |
| B | 13.7735 | 333,333 | 1,000,000 | 668,132 | 60,247 | 26,557 |
| C | 13.7735 | 333,333 | 1,000,000 | 666,048 | 62,061 | 4,694 |

Word A copies through the 135,000th one and fills all intermediate positions with zeros. Word B does the same through the 333,332nd one. Word C is a family described below.

**A is a counterexample to the stated unrestricted test.** It uses the exact cutoff selected by [the original certificate](check_pulses.py) at $10^6$. It also satisfies $q\le2n/\log n$. By the [two-adic interpolation lemma](three_splits.md) no nonzero homogeneous polynomial of degree $\le q-1$ vanishes on the entire family of lists. Since every member violates the proposed inequality, even allowing the polynomial to depend on $n,q$ cannot help. The score is already negative before $n$, so this example does not disprove a score-restricted test.

**B and C satisfy every first-passage condition on the word.** These examples use a different affordable $L$, certified at this $n$ by the same dictionary budget. They refute a version requiring the estimate to hold for every affordable cutoff even on first-passage words. They do not settle that question at the original cutoff. The cutoff matters because it affects the number of pieces and the prime factors counted. None of A, B or C satisfies $2^n\mid H$.

## The interpolated family C

Copy the actual first $m=666048$ bits, containing 332,333 ones. The next true bit is 1. Put the remaining thousand ones at positions
$$
 m+\lfloor (J-m)j/1000\rfloor+\epsilon_j,\qquad 1\le j\le1000,
$$
with $\epsilon_{1000}=0$ and independent integer choices $0\le\epsilon_j\le31$ otherwise. Fill the remaining positions with zeros. There are $32^{999}=2^{4995}$ words. The latest choice for every movable one minimizes every prefix score. The verifier checks that path through the first failure, hence every other choice first fails at the same prescribed length. No word has more than 366 consecutive zeros. Indeed the spacings without perturbation are 333 or 334, the final true mark before $m$ is at $m-2$, and the largest gap within the copied part is 21.

The first late mark comes more than 300 steps after the copied part. Each such mark is alone in its trimmed chunk since a chunk closes within 41 positions at this cutoff and each spacing is at least 302. The final chunk is also a singleton. Translation only changes factors of 2 and 3, so the same union of coefficient primes and the same $q$ apply for every perturbation. The first mismatch stays at $m$.

## The arithmetic check

The verifier [check_padded.py](check_padded.py) uses no floating point. It obtains the orbit in 16-bit blocks using $T^{16}(2^{16}a+b)=3^{16}a+T^{16}(b)$ for $0\le b<2^{16}$. This follows because the first 16 digits depend only on the residue. For each split threshold it brackets $10^6\log(3/2)$ between 584962 and 584963 by integer powers, asserting that each comparison is decided. It checks the alternative cutoff's budget using the bit length of the factorial and the upper dictionary sum from the earlier certificate.

For a first mismatch at $m<n$ the exact valuation is $m$. Indeed multiply $H$ by $3^{n-1-J}$. The analogous sum for the true first $n$ digits equals $2^n d_n$. Their difference is exactly divisible by $2^m$ by the first differing digit. This identity explains how hundreds of thousands of factors of two can occur even on an artificial word.

Let $P$ be the product of the distinct primes in all the local coefficients, over all three choices at every chunk, including 2, 3 and 7. Removing powers of 2 and 3 before factorization is optional. Trial division and multiplication give bit lengths $r=22367,63275,63260$ in rows A, B, C. Since clearing 27 gives gcd at most $27\cdot7$ and $H$ is prime to 3,
$$
 H_*\ge H/7,\qquad R_*\le P H/2^m,\qquad
 \log H< h=3+\lceil 1.585(J+1)\rceil .
$$
Thus
$$
 M>\left\lfloor\frac{101(m-r)-h}{100}\right\rfloor
 -3-\operatorname{bitlength}(q!)+5q.
$$
The resulting integer lower bounds are in the table. In particular each exceeds even the $0.001n$ extra margin in the earlier reduction.

## A quantitative constraint on repairs

Consider permitting an extra factor $2^{\lambda(n-v_2(H))_+}$ in the proposed upper bound. This leaves its implications for the true orbit unchanged. For the version covering all affordable cutoffs on first-passage words, B forces $\lambda>26557/331868>0.0800$ even if exceptional polynomials are permitted as above. For the original unrestricted test at its actual cutoff, A forces $\lambda>5773/729492$. These are necessary bounds only. The examples give no reason to assume the corrected estimate is true.

The essential distinction is exact agreement through the horizon. On any proposed first-passage word it is equivalent to the divisibility $2^n\mid H$. Deriving that the divisibility is impossible merely by assuming that the word is artificial would be circular.
