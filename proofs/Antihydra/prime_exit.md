# A single prime stopping time for the critical tilt

Let $d_0=7$, $d_{i+1}=\lceil3d_i/2\rceil$, and $r=2^{1/3}$. For each prime $p>7$, start at $i=1$ and stop at the first mismatch
$$
 (d_i/p)\ne (7/p)(6/p)^i
$$
using Legendre symbols. Let $L_p$ be the number of consecutive matches before stopping, possibly infinite. For $X>7$ put $H=\lfloor\log_2 X\rfloor$ and average with weights $\ln p$ on $X<p\le2X$. Define
$$
 M(X)=\mathbb E_p\sum_{n=0}^{\min(H,L_p)} r^n.
$$
**One sufficient estimate is $\liminf_{X\to\infty} M(X)\le12$.** Failure forces a limit above 12.24. No averaging over seed multipliers occurs. I do not know the upper bound.

## What GRH evaluates

Let $R_n$ be the rank of $A_i=6d_id_{i+1}$ for $0\le i<n$ in the rational squareclass group. Assuming Dirichlet GRH,
$$
 M(X)=\sum_{n=0}^H 2^{n/3-R_n}+O(X^{-1/6}\log^4 X).
$$
Indeed $d_i<8(3/2)^i$ for $i\le H$, hence eventually none is divisible by a sampled prime. The match event through $n$ is that all $(A_i/p)=1$. Expand its indicator as
$$
 2^{-n}\prod_{i<n}(1+(A_i/p)).
$$
Exactly $2^{n-R_n}$ products are squares by rank-nullity. Each other product $D$ has $\ln D=O(H^2)$ and contributes a quadratic character of conductor at most $4D$. The GRH bound for its weighted prime average is $O(X^{-1/2}\log^4 X)$ by the explicit formula, including removal of prime powers. See the [explicit GRH estimate](https://wrap.warwick.ac.uk/id/eprint/92816/1/WRAP-orderings-weakly-correlated-random-variables-contestants-Harper-2017.pdf#page=8) or the quadratic-field calculation in [the window argument](window_rank.md). The absolute coefficients sum to one. Summing the geometric weights costs $O(X^{1/3})$. Thus GRH gives an error tending to zero even at this moving cutoff. With fixed $n$, the ordinary prime number theorem in progressions suffices for the limiting match probability. Consequently the one-sided sufficiency argument also works unconditionally by retaining finite prefixes.

## The threshold

Let $E_n$ count odd $d_i$ before $n$. Even $d_i$ gives $A_i=(3d_i)^2$, so $R_n\le E_n$. Thus the prime series dominates the sum of
$$
 t_n=2^{n/3-E_n}
 =\frac{(4/3)^{n-E_n}(2/3)^{E_n}}{(32/27)^{n/3}}.
$$
This is exactly the proposed tilt, also found in the [exit integral](exit_energy.md). At a first failure $N$, $t_N=r$. Each ratio is $r$ or $r^{-2}$. Hence
$$
 \sum_{n=N-29}^{N+30} t_n\ge
 r\left(\frac{1-2^{-10}}{1-r^{-1}}+
 \frac{1-2^{-20}}{r^2-1}\right)>8.24.
$$
The [finite check](check_exit_energy.py) ensures $N>10^6$. The first hundred terms contribute more than 4 separately. This proves the stated gap.

[Integer tests](check_prime_exit.py) give $4.0936618<\sum_{n<10^6}t_n<4.0936619$. This is a lower bound for the prime series. Equality of ranks and counts is certified through step 512 by evaluating at primes and computing binary column rank. For the adversarial seed 21, replacing 7 in both the orbit and match condition, the first sixteen terms alone exceed 15.65.

## Where higher abc helps and where it stops

The [moving binary forms argument](path_rank.md) gives equality between rank and odd count on each sufficiently late window of length at most $\sqrt t$ starting at $t$, under its stated hypotheses. This permits a variant using an independent prime for each successive window, with boundaries $t\mapsto t+\max(1,\lfloor\sqrt t\rfloor)$ beginning at zero. Restart the sign pattern at $d_t$ in each window. In the limiting series replace $R_n$ by the sum of the separate ranks up to $n$, including the partial last window. The same expansion applies, with an extra factor at most $H$ in the error by telescoping products of probabilities. Then the rank deficit $E_n-\sum R_{\rm window}$ is eventually a fixed nonnegative integer. Thus convergence of the restarted prime moment is equivalent to summability of the critical tilt under that hypothesis. This still leaves both a numerical upper bound and any early rank loss to control. Even perfect independence of all nonsquare factors leaves the count of square factors unresolved.
