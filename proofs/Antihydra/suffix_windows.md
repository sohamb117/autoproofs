# A test with a single lcm of actual orbit values

Research argument for review. Only the large-prime refinement uses [the reported effective abc bound](https://raw.githubusercontent.com/openai/math/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L123-L131), via [the explicit partial fraction estimate](effective_cubics.md). I have not audited the external proof.

Write $d_0=7$, $d_{j+1}=\lceil3d_j/2\rceil$ and $B_j=3\sum_{i<j}(d_i\bmod2)-j$. A first failure $N$ has $B_N=-1$, $N\equiv1\pmod3$ and $B_N<B_{N-h}$ for every $1\le h\le N$. Call a suffix nonnegative if $B_N\ge B_{N-h}$.

## A counterexample on the actual orbit

The previous [cubic lcm criterion](effective_cubics.md) can exclude a first failure using any nonnegative suffix with $5(h+8)^3+h\le N$. Such a suffix need not exist even for a large surviving horizon of the correct congruence. At $N=1005061$ the balance is 500957. The shortest nonnegative suffix has length 60, and the old cutoff allows only 50. Thus a proof seeking that witness for every $N\ge10^6$ cannot work. This does not contradict the earlier formulas or exclude eventual success of that criterion.

## A longer test

Use $N\ge10^6$, $t=N-h$, $k=\lfloor(h-1)/3\rfloor$ and define
$$
 U(t,h)=\operatorname{lcm}(d_t,d_{t+1},\dots,d_N),\qquad
 Q(t,h)=3^h d_t d_N^k.
$$
These are unshifted values in the $d$ coordinate. There are no auxiliary polynomial offsets.

1. If $U>Q$ for even one $h$, then $N$ is not a first failure.
2. For **every** $1\le h\le2.25N^{1/3}$, $U>Q$ is equivalent to a nonnegative suffix.
3. For $h=\lfloor\sqrt N/2\rfloor$, a suffix with at least $9h/25$ odd inputs forces $U>2^{.002hN}Q$.
4. Under effective abc, for the same square-root length and $t\ge T_6(100\cdot2001^3)$, the product of distinct prime divisors of $U$ above $hN/10000$ alone exceeds $2^{.0005hN}Q$ under the same odd-count hypothesis. Here $T_0(x)=x$ and $T_{j+1}(x)=2^{T_j(x)}$.

This gives a sufficient target on one dyadic scale of window lengths. Proving $U>Q$ at the square-root length for every remaining $N\equiv1\pmod3$ would establish survival. A deficit on that window can still coexist with survival. The implications do not supply an all-horizon lower bound.

## Proof

All logs below are binary. Write $e$ for the count of odd inputs in the suffix and $J$ for the set consisting of $t$ and each $j+1$ with $t\le j<N$ and $d_j$ odd. At every other step the output divides three times the preceding input. Therefore
$$
 U\le 3^h\prod_{i\in J}d_i\le3^h d_t d_N^e.
$$
In particular $U>Q$ implies $e\ge k+1$, proving the first assertion.

For $i<j$ in $J$ the integer $2^{j-i}d_j-3^{j-i}d_i$ is strictly positive by the final odd input, and smaller than $3^{j-i}$ by the digit sum formula. Thus $\gcd(d_i,d_j)<3^{j-i}$. For any $r\le e$, retain $t$ and $r$ further members of $J$. The sum of pairwise distances is at most $h(r+1)^2/4$ because each of the $h$ gaps between times separates at most $(r+1)^2/4$ pairs. The product divided by the product of pairwise gcds is at most the lcm by prime valuations. As $d_N/d_t\le(8/7)(3/2)^h$ we obtain
$$
 \log(U/Q)\ge(r-k)\log d_t-1.585h
 -k(.585h+.2)-1.585h(r+1)^2/4. \tag{1}
$$

If $e\ge k+1$, use $r=k+1$, $r+1\le h/3+2$. For $h\le 2.25N^{1/3}$ divide (1) by $N$ and use $\log d_t>.5849t$. The resulting lower bound exceeds $.045$ at $N=10^6$ and only improves when $N$ increases, by substituting the maximum permitted $h$ in all negative terms. This proves assertion 2.

For the square-root length use $r=\lceil .36h\rceil$. Then $h\ge500$, $t\ge.9995N$, $h^2\le N/4$ and $r+1\le.364h$. Divide (1) by $hN$ to get a lower bound of
$$
 (.36-1/3)\cdot.5849\cdot.9995
 -1.585/10^6-(.585/2000+.2/10^6)/3
 -1.585\cdot.364^2/16>.00236.
$$

For assertion 4 use the same representatives and split the $h+1$ time indices into pieces of 2000 consecutive indices, the last possibly shorter. In each piece the retained forms are distinct by the strictly positive determinant just used. With the start of that piece as local time zero, the translated offsets $3^{2000-i}D_i$ satisfy the bounds in [section 2 of the partial fraction argument](effective_cubics.md), including when the first offset is zero. For a piece with $l$ representatives this gives at least $(l-1.23)\log d_t$ bits of radical above 3. For $l\le1$ the lower bound is automatic. Across pieces subtract the same pairwise gcd budget as in (1). Finally remove primes through $hN/10000$ once using the elementary Chebyshev bound of five times the cutoff in bits. The extra loss divided by $hN$ is at most
$$
 1.23\cdot(2/2000)\cdot .586+5/10000<.0015,
$$
since $h\ge2000$ here and $\log d_t\le.586N$. This proves the stated margin.

## Verification and the fixed-seed gap

[check_suffix.cpp](check_suffix.cpp) executed with argument 27 tests all $N\equiv1\pmod3$ through $2^{27}$, and checks survival at every length. Through this range 2,304 candidate horizons have at least one admissible old length but no old witness. The last such horizon observed was 40,046,536. Over $10^6\le N\le 2^{27}$ with $N\equiv1\pmod3$, the minimum odd proportion at the square-root length was $248/604$ at $N=1,462,267$. This verifies assertion 3's **hypothesis** throughout that finite range. It does not directly construct those enormous lcms and does not extend the community survival checkpoint.

The code computes a segment of length $2m$ by splitting its input into $x=a+2^m b$. The first $m$ digits agree with those from $a$, and $T^m(x)=T^m(a)+3^m b$. The second half uses the same rule. A ring buffer records exact scores. The shorter-suffix search asserts that the buffer search succeeds, and the million-step score agrees with the separate [million-step parity calculation](check_whole_path.py). [check_window_bounds.py](check_window_bounds.py) verifies the margins by rational inequalities and tests the underlying product bounds on 16,382 complete parity words.

For comparison only, for uniform odd starts modulo $2^M$ with $M\ge 2^{27}$ the fraction missing the sufficient 36 percent hypothesis anywhere from $2^{27}$ through $M$ is below $2^{-300}$. The bound persists after prescribing any realizable initial word of length at most $2^{27}-5792$. Indeed all subsequent bits through $M$ are fair and independent by the parity bijection. None of the windows touch that prefix because $N-\lfloor\sqrt N/2\rfloor$ is nondecreasing. The binomial exponential bound per window is at most $(481/500)^h$ since
$$
 (1/(2p))^9(1/(2(1-p)))^{16}<(481/500)^{25},\qquad p=9/25.
$$
For each $h$ there are at most $8(h+1)$ possible horizons. The sum starting at $h=5792$ is below $2^{-300}$, as verified with rational arithmetic. The start $7$ is one specified residue. Neither this estimate nor passing the finite scan excludes it from the exceptional set.
