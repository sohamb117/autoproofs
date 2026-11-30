# Counting rank drops across changing characteristics

The [masked affine-plane example](affine-rank-corners.md) quantifies how much area a rank-halving step can retain in an unrestricted binary matrix.

Let $M$ be a finite binary matrix of real rank $r$, with $2^d\ge r$. Consider a nested chain of rectangles. At each step choose any prime $p$ for which the parent has positive rank, and reduce that rank by a fraction of at least $1/q$. The prime can change after every step. For $q\ge1$, the number of steps is at most

$$
L(q,d)=2q(d+1)(2qd+1).
$$

For every positive integer $u$, a second bound is

$$
L_u(q,d)=2q(d+1)\bigl(2^u+\lfloor 2qd/u\rfloor+1\bigr).
$$

With $d\ge4$ and $u=\lfloor\lfloor\log_2 d\rfloor/2\rfloor$, the verified integer inequality is $\lfloor\log_2 d\rfloor L_u(q,d)\le20q^2d(d+1)$. [Chain bound](DensePrimeChainProtocol.lean) · [Threshold arithmetic](DensePrimePopulation.lean)

## Where the quadratic bound comes from

Group the steps according to the **parent rank in the prime field chosen at that step**. Use ranges $((1-1/(2q))R,R]$, starting at $R=2^d$ and rounding the next upper endpoint down. There are at most $2q(d+1)$ ranges. A selected prime leaves its range after the drop and stays below it on all later restrictions. At the last parent in a range, the remaining real rank $s$ exceeds $(1-1/(2q))R$. Every earlier selected prime in that range has rank at most $(1-1/q)R$ there, so its rank deficiency is at least $s/(2q)$. This comparison holds even if $s>R$. [Rank-history proof](DensePrimeHistory.lean)

All these deficiencies occur in one matrix. A nonzero maximal integral minor has absolute value at most $2^{ds}$ and is divisible by $p^{s-\mathrm{rank}_p}$ for every relevant prime. Thus at most $2qd$ earlier primes fit in this range, plus the last step. Splitting the earlier primes at $2^u$ gives at most $2^u$ below the threshold and at most $\lfloor2qd/u\rfloor$ at or above it. [Determinant charge](DensePrimePacking.lean) · [Weighted prime count](DensePrimePopulation.lean)

## Communication bounds

* **Row trees.** Suppose every cut of a row tree has the two full-column row spans intersecting in dimension at most $w$ over a field chosen independently for that edge. A balanced restriction keeps at least one third of the rows while reducing the chosen rank by at least one quarter, unless some prime already gives rank $\le2w+1$. There are at most $3^{L_u(4,d)}2^{2w+1}$ distinct rows. Alice can send the row index and Bob can announce the answer in at most $2L_u(4,d)+2w+2$ bits. The elementary bound works for every $d$ with $L(4,d)=8(d+1)(8d+1)$. For $d\ge4$ the optimized cost is at most $\lfloor 640d(d+1)/\lfloor\log_2 d\rfloor\rfloor+2w+2$. This improves the previous cubic dependence on $d$. The one-field case has a separate stronger estimate. [One-way protocol](UnrestrictedRowBranchHistory.lean) · [Fixed-field proof](row-branch-protocol.md)
* **Changing the speaker.** Alice can first identify a row class in $a$ bits and Bob a conditional column class in $b$ bits. Each nonempty cell may choose its own tree, field on every edge, and side whose vectors it uses. This adds $a+b$ bits to the optimized bound. [Cell composition](AdaptiveBranchHistory.lean)
* **Dense corners.** Suppose every rectangular restriction with rank larger than $w$ in every prime field contains a subrectangle of relative area at least $1/f$ that loses a $1/q$ fraction of the rank in some prime field. From each restriction one can reach a rectangle of rank at most $w$ over a prime field while retaining at least $f^{-L_u(q,d)}$ of its area. A monochromatic rectangle retains at least $f^{-L_u(q,d)}2^{-(w+1)}$. If the subrectangles retain all columns, there are at most $f^{L_u(q,d)}2^w$ full row profiles. [Terminal rectangles and profiles](DensePrimeTerminal.lean)
* **Interactive protocol.** Put $f=2^a$ and take $2^d\ge r+1$. A dense rank-reducing corner yields a row or column slab with rank loss at least $1/(2q)$. The compressed protocol uses at most $2(a+d+1)L_u(2q,d)+w+1$ bits. At fixed $q$ this is $O((a+d+1)d^2/\log(d+1)+w)$ for growing $d$. [Compressed protocol](DenseChainProtocol.lean) · [Prime-rank application](DensePrimeChainProtocol.lean)

The general log-rank conjecture still requires a structural existence argument. This approach needs to find a sufficiently dense reducing corner, or a restriction already cheap to compute, inside every current rectangle. The determinant argument controls the length of a sequence after those corners have been found.
