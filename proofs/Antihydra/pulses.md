# Three choices at one digit, with no missing range of horizons

Research draft for review. This is a reduction to a quantitative height inequality, not a proof of that inequality. All logs are binary. Use the [two-adic interpolation lemma](three_splits.md) and the [integer certificate](check_pulses.py). The target is modeled on [SharpHigherABC as checked by MIT, lines 378–392](https://math.mit.edu/~drew/abc/index.html). The checked statement does not give the degree and constant required below.

## Statement

Let $d_0=7$, $2d_{i+1}=3d_i+w_i$, $w_i=d_i\bmod 2$. If $n\ge10^6$ is a first failure, then for some odd $q\le 2n/\log n$ there is a family of positive rational lists of length $q$ with the following properties. Append the negative sum and take primitive integer representatives. Denote their height and radical by $H_*,R_*$.

* For every nonzero homogeneous polynomial in the positive entries of degree $\le q-1$ at least one list escapes its zero set. This is best possible since the seed entry has a fixed share of the positive total.
* Every list satisfies
$$
 H_*>2^{.001 n}\,\frac{q!}{B^q}\,R_*^{1.01},\qquad
 B=\begin{cases}32& n<2^{100},\\4&n\ge 2^{100}.\end{cases} \tag{1}
$$
* Each list is obtained by grouping consecutive parts of the exact diagonal expansion and letting two neighboring parts share a single digit at each selected boundary. Some individual digit coefficients are negative. The two coefficients at any shared position always add to the original bit. Every grouped value is positive and no proper nonempty subsum of the zero-sum tuple vanishes.

The previous [three-split argument](three_splits.md) uses only ordinary groups and occasional fractional splits. It proves the $q!/4^q$ version with a larger exponential margin starting at $2^{4096}$. Here we change the allowed lists. In particular estimates for ordinary binary groups alone would not justify this reduction.

## The split

Write $l=\log n$, $a=\log(3/2)$, $b=\log 3$, $h=a+1/3<.9183$. The word has $(n-1)/3$ ones, with last one at $J\le n-4$ since its step adds two to a nonnegative score. As in the earlier argument
$$
 S_0+\sum_{i=0}^{J}w_iD_i=2^n v=H,\qquad
 S_0=7\cdot3^{J+1},\quad D_i=2^i3^{J-i},\quad
 1\le v<8(3/2)^n.
$$
Here $v$ is integral, $3\nmid H$, and the seed exceeds the whole atom sum. Extend $D_i$ through $J+3$ by the same formula. Clearing 27 recovers integer powers of 2 and 3 throughout.

Take $L\ge12.3$ chosen below and set $W=L-2.3775$. Give position $i$ cost $a+w_i$. Starting at a one, close a chunk at the first position where its cost reaches $2W$, even if that position is a zero. Start the next chunk at the next one. Stop scanning at $J$, keeping any nonempty remainder. Trim trailing zeros after the cuts. Each trimmed chunk $[s,r]$ begins and ends in a one and has cost $T<2W+b$. Since the untrimmed completed chunks were disjoint and each cost at least $2W$, there are $M$ chunks with
$$
 q=2M+1\le hn/W+3.
$$

**Long case, $T\ge L-2.755$.** Let $i$ be the first position where cumulative cost reaches $T/2$. Since $T/2>3b$, $i\ge s+3$ and $i<r$. Put $S=\sum_{j=s}^r w_jD_j$. The right and left entries are
$$
 Y_t=t D_i+\sum_{j=i+1}^r w_jD_j,\quad S-Y_t,\qquad t=0,1,2 .
$$
The left entry exceeds or equals $D_s-2D_i>0$ and the right includes $D_r$. Also $v_2(S)=s$ and $v_2(Y_t)\ge s+3$. The two entries have distinct 3-adic valuations because the right ends in digit 1 at $r$ whereas the left ends earlier with coefficient in $\{1,-1,-2\}$. A zero coefficient at the cut simply shortens the support.

**Short case, $T<L-2.755$.** Put $i=r+3$ and take $Y_t=tD_i$ for $t=1,2,3$, again paired with $S-Y_t$. These positions exist before the next chunk since a completed chunk needed more than $2W-T>L-2$ in trailing zero costs. For the last chunk, $J+3<n$. All three values are positive and below $D_r$ since $3(2/3)^3=8/9$. Again $v_2(Y_t)\ge s+3$, so the two entries are distinct. Their common 3-adic valuation is either $J-i$ or $J-i+1$, using $3D_i=2D_{i-1}$. Both correspond to positions in the reserved zeros.

For both cases $Y_t$ is always distinguished from its partner by higher 2-adic valuation. Entries from different chunks have distinct 3-adic valuations because their position ranges are disjoint. The seed is distinct by size. Apply the [interpolation lemma](three_splits.md) with all permutations, since the pair sums have distinct 2-adic valuations $s$. This gives escape through degree $2M=q-1$. As in that note $\prod_j(Hx_j-S_0\sum x_i)$ is a degree-$q$ relation. Homogeneity preserves the tests under normalization.

## Four types of coefficients

Replace every nonzero endpoint by a 1 for cost accounting, leaving interior digits intact. In a long chunk the left support costs less than $T/2+b$ and the right costs at most $T/2+b$. Both are below $W+1.5b<L$. In a short chunk, setting the synthetic endpoint to 1 costs at most $T+2a+b<L$ since $2a+b<2.755$. When $t=3$ use $3D_i=2D_{i-1}$ for both entries before computing costs.

Thus besides the seed and factors of 2 and 3, the entries use four dictionaries of integers. For every binary word beginning and ending in 1, of length $m\ge2$ with $k$ ones and cost $am+k<L$, take
$$
 C=\sum_{j=0}^{m-1} z_j2^j3^{m-1-j}
$$
with digits either unchanged, or the last 1 replaced by $-1$ or $-2$, or the first 1 replaced by 2. For the first three types $|C|<3^m$ since the ordinary sum is at most $3^m-2^m$ and even the negative endpoint alone has magnitude at most $2^m$. For the fourth type use $|C|<2\cdot3^m$. Singletons introduce no additional primes. Put
$$
 S(L)=\sum_{\substack{m\ge2,\ 2\le k\le m\\am+k<L}}
 (bm+1/4)\binom{m-2}{k-2}.
$$
The total radical charge for all four dictionaries is at most $4S(L)$ bits, including repetitions for free. After clearing 27 the gcd divides $27\cdot7$ by the seed and $3\nmid H$. Consequently
$$
 \log H_*\ge n+\log v-\log7,\qquad
 \log R_*\le\log(42v)+4S(L).
$$
Use $\log v<3+an$ and $\log (q!)\le q(\log q-1.44)+\log q+2$ by integrating $\log x$. The log margin over $(q!/B^q)R_*^{1.01}$ is at least
$$
 .994 n-4.04 S(L)-800-\log q-q(\log q-1.44-\log B). \tag{2}
$$
The 800 is conservative. This bound is specific to a small seed. For a different odd multiplier $u$ the seed factor acquires $u$ and the upper bound on $v$ also changes. A loss of $\log u+1.01\log\operatorname{rad}(u)+.01\log u$ suffices via the same estimates.

## Checking the constants

For $10^6\le n<2^{200}$, [check_pulses.py](check_pulses.py) certifies (2) on 8,051 consecutive integer intervals $[N,U]$, splitting at $2^{100}$. It verifies $.5849<a<.585$ by integer powers and uses candidate costs $L$ in units of $1/10000$, with $.5849$ in the dictionary test. At a tied threshold the cumulative sum may count extra terms, which is harmless. Lengths $m\ge344$ cannot enter since $L\le200$. At each interval use
$$
 q\le Q=\lfloor .9183 U/W\rfloor+3,\qquad q/n\le .9183/W+3/N.
$$
Upper bound $\log Q$ by rounding $Q$ up to 12 leading bits and using the bit length of its 128th power divided by 128. The code substitutes these upper bounds into (2) divided by $n$, using $1/N$ for the small overheads and the dictionary cost per digit. The factor multiplying $q/n$ after this substitution is positive. The minimum certified margin exceeds $.002n$, and the chosen $L$ satisfies $L\ge12.3$ and $q\le2n/l$ throughout. The script certifies the size inequalities, not absence of first failures.

For $l\ge200$ choose $L=l-2\log l-2$. The number of eligible binary words is at most $2^L/2$. Indeed, use independent digits with probability $1/3$ of 1. Each prefix has probability $2^{-\mathrm{cost}}$. On any path starting with 1 the sum of the inverse probabilities of eligible prefixes is at most $1.5\cdot 2^L$ since successive ones increase the inverse probability by at least threefold. Take expectations. As $m<L/a$, this gives $S(L)\le .34n/l$. Also $q/n\le .919/(l-2\log l-4.3775)\le1.1/l$ and $\log q\le l-\log l+.14$. After reserving $.001n$ for the desired margin and $.001n$ for $800+\log q$, it suffices that
$$
 (.992-1.38/l)(l-2\log l-4.3775)>.919(l-\log l-3.30).
$$
At 200 the difference exceeds 3.9 and its derivative is positive since $(.992-1.38/200)(1-2/(200\ln2))>.919$. This completes (1).

## What remains

[check.py](check.py) directly checks all horizons through one million for 7. Together these results remove the finite gap from the **reduction**. They do not establish a sufficiently small height constant for the enlarged family. The [binomial counterexample](three_splits.md) prohibits a general constant of this size with this degree allowance. The specific restrictions here include the binary diagonal, shared digits at cost-selected positions, and a known seed. Any use of these restrictions to prove the missing height estimate must hold independently of an assumption that first failure is impossible.

**Correction.** The unrestricted test in this paragraph is false. [The integer counterexample and its scope](padded.md) leave the reduction for actual first failures above intact. The proposed test was the following. Take **arbitrary** binary strings with $w_0=1$, $J\le n-4$, and use the construction with the indicated $L$ (no condition on digit count, congruence or score). Use their actual sum $H=S_0+\sum w_iD_i$, with no assumed divisibility. Restrict to $q\le 2n/\log n$. For each $n,q$ seek one nonzero homogeneous polynomial of degree at most $q-1$ such that off its zeros the primitive lists obey $H_*\le(q!/B^q)R_*^{1.01}$. This is sufficient even if the polynomial depends on $n$. Word A in the linked note disproves this at the selected cutoff. Words B and C also test a different affordable cutoff under the exact prefix-score conditions.

[Additional exact tests](check_shared.py) use the rational cost $.585$ in place of $a$. They check 4,856 word/threshold cases including 19 short chunks that are internal to the word, with both marked and unmarked cut positions. These check the splitting identities and cost and valuation rules. They are separate from the interval certificate using the actual logarithmic cost.
