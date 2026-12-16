# How large a moment is needed on surviving multipliers?

This is an obstruction to a uniform extension of the [cubic test](pressure.md) and a finite upper bound at the actual seed. Throughout, $N=3k+1$. Write $d_0=7a$, $d_{i+1}=\lceil3d_i/2\rceil$, $w_i=d_i\bmod2$, $B_j=\sum_{i<j}(3w_i-1)$. The original question is $B_j\ge0$ for all $j$ when $a=1$.

For the [terminal masses](endpoint_mass.md) take $x=7a+1$ and initial sum $2-x$. Let $U_t$ be the sum of $t$th powers for residues and $V_t$ the corresponding normalized prime sum. Use the inequality cutoff throughout. Only the assertions on $V_t$ assume [Dirichlet GRH as reported by OpenAI](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L140-L196), via the earlier prime transfer. I have not audited that external formalization.

## Statement

* At multiplier one, $U_3<.162$ at every candidate through 301. This tests the stronger cubic inequality. Ordinary survival has been checked much farther.
* For all sufficiently large $N$, prescribe **any** surviving prefix of length $1\le L\le N/100$ starting with an odd input. There is an odd multiplier $1<a<2^{.89N}$ with that prefix that survives through $N$, yet simultaneously for all integers $t\ge2$ with
$$
 4^t\le N/(2000\ln N),
$$
one has
$$
 U_t\ge\tfrac12 4^{-t}(1+4^{-t})^{.49\lfloor.005N\rfloor},\qquad V_t>1.
$$
In particular the cubic mass can be exponentially large on these surviving targets. For a verified prefix of seven the multiplier is $1\bmod 2^L$. This excludes a uniform moment bound up to $\log_4 N-\log_4\ln N-O(1)$. The earlier sufficient and necessary test uses $\lceil\log_4(16N)\rceil$.
* This does not refute the cubic inequality for the single multiplier one.

## Signed paths and a finite upper bound

Change variables in [the tree calculation](pressure.md) by $D=-y-1$. Start at $D_0=7a$. An even input has digit $s_i=0$ and an odd input has digit $s_i=1$ or $-1$, with the first digit always $+1$. Update $2D_{i+1}=3D_i+s_i$. In the earlier notation $c_i=1-s_i$. Every path with $j$ minus signs and
$$
 \sum_{i<N}s_i\le k
$$
contributes exactly $q^j$ to $U_t$, where $q=4^{-t}$. Paths have distinct terminal cells. At $j=0$ this is exactly the original deficit test.

If there are $b$ odd inputs then $b-2j\le k$. The ranks of the $j$ minus signs among odd inputs determine the whole path. Thus the number of accepted paths with $j$ minus signs is at most $\binom{\min(N,k+2j)}j$. For $a=1$, [the C++ traversal](check_cubic_paths.cpp) counts $j\le4$ directly and [the rational checker](check_cubic_bounds.py) bounds the rest by summing this binomial bound times $64^{-j}$. Run the Python file with a C++17 compiler installed. At step $i\le194$ the state is below $8(3/2)^i<2^{126}$. Later, even if the unsigned state wraps, the low $301-i$ bits suffice and each update loses at most one bit. The checker compares to a direct arbitrary-precision enumeration through 31.

| $N$ | Counts for $j=0,1,2,3,4$ | Upper bound on $U_3$ |
|---:|---|---:|
| 19 | 0, 0, 14, 84, 217 | .003756 |
| 82 | 0, 1, 3, 42, 1545 | .017069 |
| 151 | 0, 0, 0, 11, 384 | .006211 |
| 202 | 0, 0, 0, 3, 75 | .023420 |
| 301 | 0, 0, 0, 0, 0 | .161033 |

The binomial tail becomes too large at longer lengths. A late upper bound needs additional information.

## Creating a long interval where the signed path has only even inputs

Use $r=\lfloor.55N\rfloor$, $h=\lfloor.315N\rfloor$, $b=\lfloor.006N\rfloor$. After the prescribed prefix, add $b$ odd inputs to the true orbit. Use only plus signs on the signed path to this point. At the next input choose odd again and take the first minus sign. The true state minus the signed state is now $\Delta=1$.

For the next $r$ steps follow any gap trajectory
$$
 2\Delta_{i+1}=3\Delta_i+e_i,\quad e_i\in\{-1,0,1\},\quad \Delta_0=1 .
$$
For $e_i=1$ make the true input odd and the signed input even. For $e_i=-1$ do the opposite, taking the plus sign on the signed input. For $e_i=0$ choose both even. These are consistent since the parity of the gap tells whether the input parities differ. Thus the true word is prescribed through $m=L+b+1+r$. Put $v=\Delta_r$.

We can impose $d_m\equiv v\bmod 2^h$ in addition. Indeed the true word is a bijection of the initial residue modulo $2^m$, and changing $a$ by $2^m u$ changes $d_m$ by $7\cdot3^m u$. This fixes one multiplier class modulo $2^{m+h}$. The signed state is then zero modulo $2^h$ and has all even inputs for $h$ steps. The true state has the first $h$ parities of $v$.

## Choosing the gap endpoint

The gap children of $2j$ and $2j+1$ are $3j$ and $\{3j+1,3j+2\}$ respectively. Thus all integers $1\le v<H^r(2)$ occur exactly once, for $H(n)=\lfloor3n/2\rfloor$. The size is comparable to $(3/2)^r$, since $1+(3/2)^r\le H^r(2)\le2(3/2)^r$. Choose $v$ uniformly there. With probability tending to one,

1. in every prefix of the $r$ gap digits the counts of $+1$ and $-1$ each differ from one third the prefix length by at most $.005r$,
2. every prefix of the $h$ true bits of $v$ has odd count within $.005h$ of half its length.

For the second assertion $2^h=o((3/2)^r)$ and uniform residues have independent fair bits. For the first, the distribution of $\Delta_j$ has each point mass $O((3/2)^{-j})$ by the same interval argument on descendants. A block of $l$ digits ending at time $j$ is in bijection with $\Delta_j\bmod3^l$ by reversing the gap recurrence. In fact the last sign is fixed by reduction modulo 3, and adding $3^l$ to the endpoint changes the preceding state by $2\cdot3^{l-1}$. Thus when $3^l\le(3/2)^j$ each block word has probability $O(3^{-l})$. Discard the first $\lceil.001r\rceil$ digits, then use blocks of length $\lfloor.0001r\rfloor$. On each full block the sign counts are within $.002$ times block length of their fair ternary means except with exponentially small probability, by the binomial tail bound. The initial part and one partial block cost at most $.0012r$ for large $r$. This proves both assertions without an independence assumption between them.

## Balance and amplification

The true balance through the gap part stays nonnegative since $2b>.015r$. During the $h$ steps after it, the additional balance at prefix length $i$ is at least $.5i-.015h$. At their end the balance is at least $2b-.015r+.485h$, greater than the remaining length $n=N-m-h\le .135N+O(1)$. Every further lift of the multiplier is safe through $N$.

On the signed path take the balance with opposite sign, $\sum(1-3s_i)$. After $m+h$ steps this is at least
$$
 h-2L-2b+4-.015r>2n .
$$
Thus **every signed continuation** meets the terminal cutoff, even the one with all remaining inputs odd and all signs plus.

Set $l=\lfloor.005N\rfloor$ and choose the next $l$ multiplier bits uniformly. The signed state at $m+h$ is uniform modulo $2^l$ by the odd affine coefficient. For any $q=4^{-t}$, at each odd signed input choose minus with probability $q/(1+q)$ and otherwise choose plus. Over the random starting residue and the choices, the next $l$ input parities are independent fair bits. Each step consumes one low bit, with odd multiplier on the remaining high part after conditioning on the chosen sign. Consequently, except on an exponentially small fraction of lifts, the conditional probability of seeing at least $.49l$ odd inputs is at least half, by a binomial bound and Markov. Use the union bound for the $O(\ln N)$ different powers. Avoid multiplier one and take a positive representative below $2^{m+h+l}<2^{.89N}$.

For a path segment with $u$ odd inputs, the ratio of its weight to its sampling probability is $(1+q)^u$. Complete each segment with only plus signs. The original minus sign costs $q$, so the announced bound follows. At $q\ge2000\ln N/N$ even the estimate $\ln(1+q)\ge q/2$ gives a lower bound tending to infinity. Uniformly in the indicated powers, $U_t^{1/t}$ stays bounded above 1 by a positive margin for large $N$ because $t\le\ln N/\ln4$. The prime comparison $|V_t^{1/t}-U_t^{1/t}|\le2\epsilon+\epsilon^2$, $\epsilon=1000/N^2$, gives the prime claim.

## Explicit million-step example

[check_cubic_mimic.py](check_cubic_mimic.py) uses Python with gmpy2. It constructs an odd multiplier with bit length 890001 whose unsigned big-endian SHA256 is `9411a1a51e87349ca1357f2e054f7479ee84dc64b2a359c7c2f87b085ecd200a`. The finite constants here differ slightly from the asymptotic proof. The multiplier is $1\bmod 2^{10000}$. The code checks the true and signed paths by integer iteration. At $m=566001$ their respective balances (opposite sign convention on the signed path) are $16068,-17049$. At $m+h=881001$ the balances are $173283,297951$. The latter exceeds twice the remaining length. The true minimum through the tested positive prefixes is 2, and the true balance at 890001 exceeds the remaining 109999.

Instead of sampling, the code forces the signed state to be $-1\bmod 2^{9000}$ after its 315000 even inputs. This uses the inverse of $3^{315000}$ in the prescribed residue before those steps. There are 9000 successive odd inputs if no new minus sign is taken. We can either keep all plus signs or choose any one of these positions as a second minus and use only plus thereafter. These paths are distinct and all pass the cutoff, giving
$$
 U_3\ge1/64+9000/4096=9064/4096>2.21.
$$
The prime comparison gives $V_3>2$ under GRH. Each of these paths had already crossed the signed threshold strictly before time $N$. Consequently imposing first passage on the signed balance removes this particular contribution. That restriction retains the genuine no-overlap path at a first failure of seven. No general upper bound for the restricted sum follows from this observation.
