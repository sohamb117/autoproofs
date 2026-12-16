# A quadratic-residue existence test with a constant probability gap

This reduction uses the actual gap seven. It assumes the [reported extended RH theorem](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L224-L245) for quadratic fields and the rationals. It leaves an upper bound on solvability open. No priority claim is intended.

## Statement

Set $N=3k+1\ge10^6$, $Q=2^N$, $X=N^{10}$ and $t=2k+2$. Draw $t$ primes independently in $(X,2X]$ with probabilities proportional to $\ln p$. For **any prescribed** vector $s\in\{-1,1\}^t$ ask whether there exists one integer $64Q\le U<65Q$ satisfying both conditions below.

1. Under $T(x)=\lceil 3x/2\rceil$ the upper and lower trajectories satisfy
$$
 T^i(U)\bmod 2\ \ge\ T^i(U-7)\bmod 2\qquad(0\le i<N).
$$
2. At each sampled prime $p_j$ the Legendre symbol of $U(U-7)$ equals $s_j$. Zero is excluded.

Write $P_s$ for the probability of existence. In particular one can always prescribe all plus signs, asking for two nonzero values of equal quadratic character at every sampled prime.

**Theorem.** Writing $E_N(7)$ for the number of odd terms starting at seven, including the initial term, one has
$$
 3E_N(7)\ge N\ \Longrightarrow\ P_s<.251,\qquad
 3E_N(7)< N\ \Longrightarrow\ P_s>.332.
$$
Thus an upper bound of $.30$ for even one prescribed pattern per candidate horizon would suffice for Antihydra, with the [finite check](check_carry.cpp). The pattern must be fixed before the primes are drawn. A first failure necessarily occurs at such a candidate horizon since the balance starts at zero and has increments $2,-1$.

This differs from the [prime product test](shifted_pairs.md). There is no product used as an initial condition, and the probability threshold no longer shrinks exponentially. The search for a witness in a sampled instance may still take exponential time.

## 1. Why the paired products do not repeat a square class

For $U$ in the interval write $U(U-7)=d r^2$ with $d$ positive squarefree and $r>0$. Then $x=2U-7$ satisfies
$$
 x^2-4d r^2=49.
$$
No $d=1$ is possible since the two positive integral factors $x\pm2r$ would have product 49 with $x>49$.

Suppose $V>U$ has the same $d$ with corresponding $y=2V-7$ and $s>0$. Then
$$
 0<2\sqrt d\,(xs-yr)
 =\frac{49(y^2-x^2)}{x\sqrt{y^2-49}+y\sqrt{x^2-49}}<1.
$$
Indeed $1<y/x<1.02$, and each square root is greater than $.99$ times its leading variable. The upper bound follows from $49(1.02-1/1.02)/1.98<1$. This contradicts integrality. The interval translation by $64Q$ is free since the parity conditions only depend on residues modulo $Q$. Its purpose is to make this determinant bound strict.

## 2. Prime estimates with uniform errors

Let $A$ be any of the products or the product of two different ones. It is a nonsquare by section 1 and $\ln(4A)<4N$. Put $L=\ln N$. For $Y=X,2X$ apply [Grenié and Molteni, Corollary 1.2](https://sites.unimi.it/molteni/research/papers-pdf/33-molteni-Explicit_versions_of_the_prime_ideal_theorem_for_Dedekind_zeta_functions_under_GRH.pdf#page=2) to the fields of $f(z)=z^2-A$ and $f(z)=z$. With degree $m\le2$ and $\ln|\Delta|\le4N$, the error in $\psi_K(Y)$ from $Y$ is at most
$$
 \sqrt Y\big[(\ln Y/(2\pi)+2)\ln|\Delta|+m((\ln Y)^2/(8\pi)+2)\big].
$$
Replacing $\psi_K$ by the sum of $\ln p$ times the number of distinct roots costs at most $2\sqrt Y\ln Y+8N$. Indeed non-prime norms contribute only over $p\le\sqrt Y$, with at most $2\ln Y$ per prime. At primes outside the polynomial discriminant the degree-one count equals the root count, and all remaining primes cost at most twice the log discriminant. With $\ln Y\le11L$ the combined error at each endpoint is below $20\sqrt Y NL$.

The linear case gives total prime weight $W>X/2$. Subtract the two interval estimates, using $\#\{z:z^2=A\bmod p\}-1=(A/p)$, to obtain
$$
 |\mathbb E_p (A/p)|\le 200L/N^4.
$$
The probability of $p\mid A$ is at most $4N/W$. For one prescribed sign the indicator away from zero is $(1+s\chi)/2$. For two signs multiply these expressions and use multiplicativity. The cost of excluding zeros is bounded by the probability just given. Thus single and joint probabilities equal $1/2$ and $1/4$ respectively up to **relative** error at most $1000L/N^4<N^{-3}$. Independence across the $t\le N$ draws gives relative error below $.001$ for the entire list, uniformly in $s$.

## 3. The exact separation

There are $M=2^{N-E_N(7)}$ candidate integers before sieving. To see this, the lower parity word over the complete residue interval runs through each binary word once. Two seeds differing by $2^a$ times an odd number agree through the first $a$ digits and differ at the next one by the affine recurrence. As long as the digit inequality holds, the difference of the two trajectories follows $T$ starting at seven. Each odd difference forces lower bit zero and upper bit one. Each even difference admits either lower bit, with the upper bit equal. This proves the count in both directions.

Let $H$ count surviving candidates for the random prime list and put $\lambda=M2^{-t}$. The uniform estimates give
$$
 .999\lambda\le \mathbb E H\le1.001\lambda,
 \qquad \mathbb E H^2\le1.001(\lambda+\lambda^2).
$$
For survival $E_N(7)\ge k+1$ so $\lambda\le1/4$ and the first moment suffices. For deficit $E_N(7)\le k$ so $\lambda\ge1/2$ and Cauchy gives
$$
 P_s\ge\frac{(\mathbb E H)^2}{\mathbb E H^2}
 \ge\frac{.999^2}{1.001}\frac{\lambda}{1+\lambda}>.332.
$$

**A deterministic version.** Given a list of $t$ primes, discard pairs with any zero and count distinct sign vectors realized by all admissible pairs. Survival implies at most $2^{t-2}$ patterns for every list. Deficit implies that some list realizes more than $.332\cdot2^t$ patterns, by averaging the theorem over signs. In fact the fraction of lists exceeding $2^{t-2}$ is greater than $(.332-.25)/.75>.109$. Such lists necessarily have at least $t-1$ distinct primes. A bound of $.30\cdot2^t$ for every list suffices.

## 4. Scope and checks

The [integer experiment](check_gap_sieve.py) verifies distinct square classes for the gap seven intervals through $N=14$. It computes exact probabilities by dynamic programming over sets of remaining candidates for an illustrative **uniform** distribution on primes in $(100000,200000]$, independent draws with replacement and all plus signs. These small tests use different weights and sizes from the theorem.

| N | Gap | Unsieved pairs | Probability of existence |
|---:|---:|---:|---:|
|4|7|2|.124282|
|4|21|8|.398741|
|7|7|2|.031694|

The gap-21 example checks the finite procedure only. The determinant estimate above was proved for seven. The characters distinguish different witnesses almost independently in pairs, regardless of the parity restriction. The remaining challenge is to bound the sign patterns realized by the two simultaneous trajectories. A bound using only pairwise character cancellation cannot supply this, since section 3 applies to any subset of the same size.
