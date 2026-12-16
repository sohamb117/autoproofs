# Two tests of the whole-term higher abc route

These are elementary counterexamples to extensions of [the weighted-cut reduction](whole.md), for independent review. They leave the [reported SharpHigherABC statement](https://math.mit.edu/~drew/abc/index.html) intact. They do not determine survival at all horizons for seed seven.

Use $T(d)=\lceil3d/2\rceil$, $w_i=T^i(d_0)\bmod2$, $y_i=T^i(d_0)-1$. All logs are binary. In both tests we use only consecutive nonempty groups of the positive entries
$$
 3^n y_0,\qquad (1+w_i)2^i3^{n-1-i}\quad(0\le i<n)
$$
and permutations. Their sum is $H=2^ny_n$. Append $-H$ and normalize by the common gcd. Write $q$ for the positive count, $H_*$ for primitive height and $R_*$ for the radical of the primitive product. In each test a family of such lists escapes **every** nonzero homogeneous polynomial of degree at most $D=\lfloor.159n\rfloor$ in the positive coordinates, while every list has $H_*>2^{.009n}q!R_*^{1.01}$ and $q<.854n/\log n$.

* At $n=10^6$ this happens on the genuine seed-seven orbit with 499,501 ones and no failure. The partitions differ from the cost-selected cuts. This is a finite test, below the threshold of [whole.md](whole.md).
* For infinitely many $n$ it happens at genuine first failures with variable odd multipliers of seven, even with an arbitrary common surviving prefix beginning in 11 of length at most $.024n$. This permits agreeing with seven through any fixed verified prefix. The seed is a separate entry here. The exceptional polynomial is common to all starts at the given dimension, as in the general higher abc statement.

## 1. A surviving orbit with a small radical

[The search](whole_search.cpp) uses dynamic programming to partition the suffix starting at $R=83043$ into 39,653 consecutive groups of length 8 through 39. Each stripped coefficient
$$
 \sum_{j=0}^{u-1}(1+w_{s+j})2^j3^{u-1-j}
$$
has all prime factors at most 15,000. The [length certificate](whole_path.txt) is checked by [check_whole_path.py](check_whole_path.py) independently of search optimality. The search uses unsigned 64-bit arithmetic, safe because $2\cdot3^{39}<2^{64}$.

Take $m=2300$, $q=41953$. Use all $\sum_{j=2}^q j r_j\le159000$ as in [the weighted interpolation lemma](whole.md). Peel off groups from the right. For $j>m$ let $a_j$ be the original starting boundary of group $j$, so $a_{m+1}=R$. With current right endpoint $e$, choose the new start
$$
 \min(a_j,e-1)-r_j.
$$
The displacement $z_j$ to the left from the original boundary satisfies $z_j=r_j+\max(0,z_{j+1}+1-u_j)$ with $u_j$ the original length and $z_{q+1}=0$. Thus $z_j\le s=\lfloor159000/(m+1)\rfloor=69$. There are at most $s$ positive displacements. Indeed each step from a positive $z_{j+1}$ uses at least one unit of displacement before adding $r_j$, and the final $z_{m+1}$ pays for its own positivity. At most $2s$ blocks change. Each new length is at most $u_j+r_j$, hence the changed blocks cover at most $79s$ digits.

There are at least $R-s$ digits left, enough to peel lengths $1+r_j$ for $2\le j\le m$ and leave the seed group. The weighted lemma now applies. Unchanged suffix coefficients together cost at most 21,417 bits of log radical by the primorial. Charge the changed blocks and the first $m$ groups as in [whole.md](whole.md). With common gcd $g$ we have
$$
 \log R_*\le\log y_n-\log g+21417+1.585(R+79s)+m+2+2s .
$$
The script checks the parity path, whole partition, prime divisors and integer margins. It finds
$$
 \log H_*-1.01\log R_*-\log(q!)\ge244654.
$$

## 2. An infinite family with the prescribed first failure

### A word with a common square

Take $M\equiv4\pmod6$ sufficiently large, $n=6M+1$, $G=3^M-2^M$. The following array has six rows. Read along the rows, then append one zero.
~~~
1111110000
1000100100
1000000000
1111001110
0000010010
0000001000
~~~
Immediately after the first column insert $M-10$ new columns. Each may be either $100100$ or $011000$ read downwards. Make the top row begin with the desired prefix by choosing the second option exactly at its zeros. Use the first option for all remaining insertions. Assume the chosen prefix starts with 11, survives and has length at most $.024n$.

The base word has score $3\#1-\text{length}$ nonnegative up to the last step, where the score is $-1$. Insertions in the first row follow the surviving prefix and then add twos. Let $K=M-10$ and $Z$ be the number of second-option columns. At the end of the first row the inserted score is $2K-3Z$. Throughout the second row it stays at least $K-3Z>0$ since $Z\le.024n$. After two rows each inserted column has contributed exactly 1. The third row can decrease this by at most $K$ in total. After three rows each inserted column has contributed 0 or 3. During the fourth row its contribution changes to 2, and in the last two rows to 1 and then 0. Hence the score at each old digit is at least its original value, and throughout each insertion the base score before the insertion plus the extra contribution is nonnegative. The appended zero is the first failure.

Put
$$
 F=\sum_{i<n}(1+w_i)2^i3^{n-1-i}.
$$
We claim $G^2\mid F$. Write $z=2/3$, $u=z^M$ and
$$
 P_i(X)=\sum_{j:\ i+jM<n}(1+w_{i+jM})X^j,\qquad 0\le i<M.
$$
Use cyclically indexed integer arrays $s,t$ given before insertion by
~~~
s =  9  8  8  8  8  8  8  8  8  8
t = 12 18 18 18 18 19 19 17 16 13
~~~
Insert $(8,18)$ at every new column. Directly summing each column, including the final appended zero in column zero, gives
$$
 P_i(1)=3s_i-2s_{i+1},\qquad
 P_i'(1)=3t_i-2t_{i+1}+3s_0[ i=0 ] .
$$
Both new column types have the same sum 8 and first moment 18. Summing against $z^i$ gives $3s_0(1-u)$ and $3t_0(1-u)+3s_0$, respectively. The Taylor expansion at 1 therefore gives
$$
 F/3^{n-1}=\sum_i z^iP_i(u)\in(1-u)^2\mathbb Z[1/3].
$$
Since $G$ is prime to 3 this proves the claim.

### Realizing the word by odd multipliers

Here $G$ is coprime to 42 by $M\equiv4\pmod6$. Choose $1\le h_0\le7\cdot2^n$ by
$$
 3^n h_0\equiv-F/G^2\pmod{2^n},\qquad G^2 h_0\equiv-1\pmod7.
$$
Use $h=h_0+7\cdot2^n j$, $0\le j\le D$, and $y_0=G^2h$. The prescribed endpoint $y_n=(3^n y_0+F)/2^n$ is an integer multiple of $G^2$. Every intermediate value is integral because a first half-integer would acquire a doubled reduced denominator at every subsequent step. Integrality forces the prescribed parity of $d_i=y_i+1$. Thus $d_0=7A$ for an odd positive $A$, and $v_2(y_0)=1$ by the initial 11. If the chosen prefix is that of seven through length $L$, then $A\equiv1\pmod{2^L}$ by the parity bijection. The multipliers grow with $n$.

### Interpolation across starts

Keep the seed term separate. Use $Q$ groups of digits and let $q=Q+1$. The weighted interpolation lemma applies to the digits alone with no seed, provided the first group is nonempty. Their end valuations still distinguish the groups. At $j=2$ the candidate last values have the same 3-adic valuation, and their complementary entries have strictly larger valuation. Thus no two candidates are complements and the two factors at each stage are distinct. This replaces the seed-size argument.

If a homogeneous polynomial of degree at most $D$ vanished on every list, put the seed coordinate first and fix a digit grouping and permutation. Passing back to unnormalized coordinates, the polynomial in the seed value has $D+1$ distinct roots. Each coefficient therefore vanishes on every digit configuration. Each coefficient is itself homogeneous in the digits, so the lemma forces the original polynomial to be zero. The use of a **common polynomial over starts** is essential.

### Size estimates

Let $l=\log n$, $m=\lceil\sqrt n\rceil$, $R=\lceil.08n\rceil$. In the suffix $[R,n)$, the only long stretches not constant are in rows 2, 3 and 4 at inserted positions corresponding to the prescribed prefix. They occupy at most $.072n$ positions altogether. The first row's prescribed digits end before $R$. Split the suffix at the three interval endpoints on each side and at all base digits and row boundaries. This makes a bounded number of intervals. Partition the prescribed intervals into blocks of length $\lfloor.95l\rfloor$ and the constant intervals into blocks of length $\lceil l^2\rceil$, allowing shorter remainders. Call their count $k$. Set $Q=m+k$. Then for large $n$,
$$
 q\le(.072/.95+o(1))n/l<.077n/l .
$$

Peel these $k$ blocks from the right with the indicated fixed lengths plus $r_j$, for $Q\ge j>m$. The total extension is at most $D/(m+1)=O(\sqrt n)$. A block of unchanged length can shift left by at most this amount. All blocks touching a region within this distance plus $2\lceil l^2\rceil$ of any of the boundedly many interval boundaries together cover $o(n)$ digits, as do all blocks whose length changes. For all other short blocks charge the dictionary of at most $2^{.95l}$ binary words, each costing $O(l)$ bits. For all other long blocks only the two constant words occur. Their combined cost is $o(n)$.

In the prefix peel lengths $1+r_j$ down to $j=2$ as before. The budget leaves at least $R-O(\sqrt n)-m-D/2>0$ digits for group 1. The prefix contributes at most $.08bn+o(n)$ bits to log radical, $b=\log 3$. A suffix group of length $O(l^2)$ bounds the odd common gcd apart from powers of 3 by $2^{O(l^2)}$. There is no factor 3 by the last group, and the seed has 2-adic valuation one. Thus normalization loses $o(n)$ bits.

Put $y_n=G^2 v$. The contribution of the two endpoints apart from 2 and 3 is at most $Ghv$. Therefore
$$
 \log H-\log R_*\ge n+\log G-\log h-.08bn-o(n)
 \ge (b/6-.08b)n-o(n).
$$
Also $\log H\le(b+1+b/3)n+o(n)$ and the previous bound implies $R_*<H$. Consequently
$$
 \log H_*-1.01\log R_*-\log(q!)
 \ge (b/6-.08b-.01(b+1+b/3)-.077)n-o(n)>.025n
$$
for all sufficiently large $M$. This proves the second obstruction.

[The finite verifier](check_square_tiles.py) checks the carry identities, scores, divisibility, CRT and four realized trajectories per test word. The asymptotic estimates are separate. The construction uses large starts and fewer groups than the cost-selected family. Neither obstruction establishes or refutes the required bound on precisely those lists of a first failure from seven.
