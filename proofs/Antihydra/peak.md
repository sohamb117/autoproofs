# A counterexample to the global smoothness estimate

The [previous proposed bound (1)](symmetric.md) is false. With exactly the same measure $\nu$, the following bound goes in the other direction:
$$
 \ln\int_{\mathbb R}(1+x^2)^{520}\widehat\nu(x)^2\,dx>280333.
$$
The integral is allowed to be infinite. This refutes the proposed constant, without deciding convergence. It says nothing adverse about the balance of seed 8.

## Certificate

Let $k$ be the positive integer in [peak.hex](peak.hex), of bit length 2925. Run `python3 verify_peak.py` in this directory. [The verifier](verify_peak.py) uses integer operations and exact fractions. The following numbers suffice to audit its conclusion.

* $k\ge2^{2924}$.
* $-\ln\widehat\nu(k)\le913743$.
* Among the first 5100 values of $a^j k$, exactly 227 have distance from integers strictly greater than $1/3$.

For $\psi(x)=(2+\cos(2\pi x))/3$ the logarithm of the transform is a sum of terms $\ln\psi(x)$ at $x=a^j k$ and $x=2(a^j k-a^{j+10m}k)$, with multiplicities 864 and $12-m$. All distances are computed as rational numbers. Round them **up** on a grid of mesh $1/8192$. For every grid point short of $1/2$, replace $\pi$ by $355/113$ in the cosine argument. This remains below $333/106<\pi$, and cosine is decreasing. The degree-14 cosine Taylor polynomial at that argument is a lower bound by the alternating remainder. At $1/2$ use $-1$ directly. This gives an upper bound for $z=(1-\cos(2\pi x))/3$. Round it up with denominator $2^{48}$. Bound $-\ln(1-z)$ from above by the first 24 terms plus $z^{25}/(25(1-z))$, rounding all nonnegative quantities up.

At $j=5100$ we have $a^jk<1/100$. Each of the remaining 930 series tails costs at most $7(2/100)^2/(1-a^2)$ using the elementary quadratic bound in [the reduction](symmetric.md). Thus 5 suffices for the sum of the discarded tails. On $[k,k+1/40000]$ the log transform changes by at most one by the Lipschitz estimate there. Therefore a lower bound on the log integral is
$$
 1040\cdot2924\ln2-2\cdot913743-2-\ln40000>280333.
$$
The rational lower bound $\ln2>693147/10^6$ follows by seven positive terms of the series for $2\operatorname{atanh}(1/3)$.

## How the witness was found

[The optional search](find_peak.py) keeps a beam of 100 integers for 5000 stages starting from 1. At even $k_i$ take $k_{i+1}=3k_i/2$, at odd $k_i$ allow both adjacent integers to $3k_i/2$. Write $e_i=2k_{i+1}-3k_i$. The cost for appending $e_i$ is $e_i^2+2e_i\sum_{h\ge1}a^h e_{i-h}$, taking unspecified past errors as zero. This comes from the squared norm of the geometric sums of future errors, extended backwards with zeros and multiplied by 5. The search uses floating point only to choose a candidate. Its precision and the optimality of the search are irrelevant to the integer verification.

The orbit-specific frequencies $K\beta^{N-1}/2$ obey the outer-third restriction at all first $N$ scales. The large peak exploits departures from that restriction. The [filtered test](filtered.md) accounts for them.
