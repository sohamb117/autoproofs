# Three choices per pair in the higher-abc reduction

Research argument for review. The external target is [SharpHigherABC, lines 378–392 of the MIT check](https://math.mit.edu/~drew/abc/index.html). In particular the polynomial is homogeneous in the first $q$ coordinates of a zero-sum $(q+1)$-tuple. Its degree and the size of the additive height constant are not bounded in that statement in the way needed below. This note proves a conditional reduction using an elementary interpolation result. It does not claim those bounds follow from the checked statement.

All logarithms are binary. Let $d_0=7$, $2d_{i+1}=3d_i+w_i$, $w_i=d_i\bmod2$. Suppose the first failure occurs at $n$, and write $l=\log n$. For $l\ge4096$ I obtain an odd $q\le .97n/l$ and a finite family of positive $q$-tuples with the following properties.

1. No nonzero homogeneous polynomial of degree at most **$q-1$** vanishes on the entire family.
2. For every tuple adjoin the negative of its sum, then divide by the common gcd. Write $H_*$ for the maximum magnitude and $R_*$ for the radical of the product. Then
$$
 H_*>2^{.02n} (q!/4^q) R_*^{1.01}. \tag{1}
$$

The family uses the exact diagonal exponents of the orbit. It allows cutting some terminal pieces of segments into fixed rational fractions. A variant below keeps all the atoms indivisible. The threshold $2^{4096}$ is a convenient proof threshold, far beyond verified orbit lengths. For smaller lengths the [two-choice construction](toggles.md) still applies with its smaller degree guarantee.

## 1. Interpolation lemma

Suppose there are $M$ independently variable pairs of positive reals, each with a fixed sum $S_i$, and optionally some fixed positive entries. Allow all permutations of the resulting $q$ entries. Each pair admits three different **unordered** splits. Suppose all entries are distinct in each list. Require the $v_2(S_i)$ to be distinct and each split to have an entry $Y$ with $v_2(Y/S_i)\ge3$. All entries are rational. Then no nonzero homogeneous polynomial of degree $\le 2M$ vanishes on all the lists.

To prove this, take a homogeneous relation of least degree $D\le2M$. It is symmetric, since subtracting a transposed copy and dividing by the corresponding coordinate difference would otherwise give a lower-degree relation. By the fundamental theorem on symmetric polynomials and Newton's identities, write it in the algebraically independent power sums $p_1,\ldots,p_q$ of weights $1,\ldots,q$. Setting $p_1$ to the fixed positive sum leaves a nonzero polynomial in the remaining variables, since homogeneity fixes the exponent of $p_1$ given the others. It cannot be constant. Let $r$ be its highest ordinary degree after this substitution. Then $1\le r\le M$. In its degree-$r$ part the largest power sum index is at most $J=\min(q,D-2(r-1))$.

**Two-adic rank.** Take any $m\ge1$ of the pairs. For each pair take its two increment vectors on coordinates $p_2,\ldots,p_J$, relative to its first split. These vectors span when $J\le 2m$. It suffices to show this for $J=2m$ and project.

For a given pair write $S$ for its sum and $Y_0,Y_1,Y_2$ for the three high-valuation entries. Put $g_j(Y)=(S-Y)^j+Y^j$. Replace the two rows of increments by the first divided difference at $Y_0,Y_1$ and twice the second divided difference at all three nodes. Divide column $j$ by $j$. These operations preserve rank. The resulting rows in column $j$ take the form
$$
 S^{j-1}U_j,\qquad S^{j-2}V_j ,
$$
where $U_j,V_j$ are 2-integral, $U_j\equiv-1\bmod2$ for $j\ge2$ and $V_j\equiv j-1\bmod2$ for $j\ge3$. Indeed expand $(1-z)^j+z^j$ at $z=Y/S$. For a monomial of degree $d$ its divided difference of order $e=1,2$ is a homogeneous integral polynomial of degree $d-e$ in the nodes if $d\ge e$, and zero otherwise. This follows by the geometric sum identity or its iteration. For $d>e$, the binomial coefficient after division by $j$ loses at most $v_2(d)$ bits by $\binom jd/j=\binom{j-1}{d-1}/d$. The extra $z^j$ obeys the same bound. The nodes contribute at least $3(d-e)>v_2(d)$ bits. The leading terms give the stated residues. At $j=2$ the additional quadratic term changes the second row, which is why we use only one row for the first column.

Retain just the first row for the pair with largest $v_2(S)$ and both rows for each remaining pair. In the determinant expansion the valuation lower bound for each assignment is the sum of $(j-e)v_2(S)$ over its entries. By strict rearrangement the minimum is attained precisely by assigning column 2 to the single row and the consecutive column pairs $(3,4),(5,6),\dots$ in decreasing order of $v_2(S)$. Within each such pair the two orders tie. After factoring out the minimum power of 2 the leading determinant is odd, since the single entry is odd and the two rows modulo 2 in consecutive columns are $(1,1)$ and $(0,1)$ in some column order. Thus the determinant is nonzero. This proof also handles $m=1$.

**Finish by mixed differences.** Polarize the top ordinary degree part as a symmetric $r$-linear form on the coordinates through $J$. Taking differences on any $r$ distinct pairs kills lower-degree terms and evaluates $r!$ times this form on the chosen increment vectors. Thus all these evaluations vanish. With $r-1$ arguments fixed on distinct pairs there remain $m=M-r+1$ pairs and $J\le 2m$, so the last argument may be arbitrary. Free one slot at a time, avoiding only pairs still fixed. This forces the form to vanish identically, a contradiction.

## 2. Building the pairs with bounded radical

Write $a=\log(3/2)$, $b=\log 3$, $h=a+1/3<.9183$. There are $k=(n-1)/3$ marked positions $i_1<\cdots<i_k=J$ in a first failure. Iteration and division by $3^{n-1-J}$ give
$$
 S_0+\sum_{j=1}^k 2^{i_j}3^{J-i_j}=2^n v=H,\quad
 S_0=7\cdot3^{J+1},\qquad 1\le v<8(3/2)^n.
$$
Here $v$ is integral since $2^n$ is coprime to 3. Keep $S_0$ separate.

**A gap cost with a reserve for long gaps.** Set $R=\lfloor l^2\rfloor$. Break the marks into segments at gaps $g>R$. This gives at most $1+n/l^2$ segments. On $1\le g\le R$ use
$$
 \pi_g=(1-1/l)2^{-1-ag}+1/(lR),\qquad c_g=-\log\pi_g .
$$
This is a subprobability since $\sum_{g\ge1}2^{-1-ag}=1$. In particular $1<c_g\le d=3\log l$ and $c_g\le 1+ag+2/l$. The total cost of all internal gaps is at most $(h+2/(3l))n$. This construction preserves the leading cost of the critical tilt and caps the cost of any gap retained.

Put $L=l-7\log l$, $W=L-3d=l-16\log l$. Starting afresh at each segment, close a chunk as soon as the sum $T$ of its internal gap costs reaches $2W$. Begin the next chunk at the next mark. Retain a nonempty final remainder as its own chunk. Thus $T<2W+d$. There are $M$ chunks with
$$
 q=2M+1\le 3+(h+2/(3l))n/W+2n/l^2\le .97n/l
$$
for $l\ge4096$, by monotonicity of $(\log l)/l$ and $l/2^l$.

For $T>L$ let $p$ be the index of the first mark in the chunk at which cumulative internal cost reaches $T/2$, counting the first mark as index 1. Split immediately after mark $p-1,p$ or $p+1$. Both parts have cost at most $T/2+2d<L$ and contain at least three marks since $L/2>5d$. The total $S$ has valuation equal to the first position, and the right part $Y$ starts at least three positions later. These are three different unordered splits since $Y$ is distinguished by its higher valuation.

For $T\le L$ (only possible at a segment end), use $Y/S=8/65,16/65,24/65$. Clearing 65 once globally suffices. All pairs satisfy the valuation requirements. The seed exceeds the entire atom sum since the geometric series of all atoms is below $3^{J+1}$. For a long chunk each of its two parts exceeds the sum of all later atoms. Indeed the third-from-last mark of that part has any later chunk starting at least three positions after it, with geometric tail ratio at most $3(2/3)^3<1$. For a short chunk, the next segment starts more than $R$ positions after the final mark, giving tail ratio at most $3(2/3)^R<8/65$. Within each split the two valuations differ. These observations verify distinctness.

**Radical budget.** Every ordinary group or entire fractionally split chunk with first and last positions $s,t$ contributes only a coefficient
$$
 C=\sum_{i\text{ in group}}2^{i-s}3^{t-i}<3^{t-s+1}
$$
apart from powers of 2 and 3 and the fixed fractional factors. Its internal gap word costs at most $L$. For each possible count of gaps the sum of products of $\pi_g$ is at most one, giving at most $2^L$ such words. There are at most $l+1$ possible counts and $t-s\le l^3$. Therefore all distinct coefficients together contribute at most
$$
 (l+1)2^L b(l^3+1)< 4 n/l^3
$$
bits of log radical. Repeated occurrences are free.

After clearing 65 the common gcd is at most $65\cdot7$. Indeed the seed bounds it by $65\cdot7\cdot3^{J+1}$ and $H$ is prime to 3 by its last atom. Only primes at most 65 are introduced by the fixed splits, seed and clearing. Thus
$$
 \log H_*\ge n+\log v-\log7,\qquad
 \log R_*\le \log v+4n/l^3+400.
$$
Subtract $1.01\log R_*$ and $\log(q!/4^q)\le q\log q\le .97n$. Since $\log v<3+an$, the margin exceeds $.02n$. This proves (1).

## 3. Exact scope

The degree $q-1$ is sharp for this family. With $x$ denoting the positive coordinates the nonzero homogeneous polynomial
$$
 \prod_{j=1}^q\left(H x_j-S_0\sum_{i=1}^q x_i\right)
$$
of degree $q$ vanishes on every permutation, even after primitive normalization. This polynomial depends on the instance. The sharp higher abc theorem instead has to choose one polynomial for all instances in each dimension.

If fractional cutting is disallowed, keep every short chunk as one fixed entry. The same proof gives degree $2M'$ where $M'$ counts long chunks, hence at least $q'-2-n/l^2$ for the resulting $q'$ entries. This is $(1-o(1))q'$ since every chunk contains at most $2W+d+1$ marks and the number of marks is $(n-1)/3$. The radical and height inequalities persist. This version uses only grouping and permutation.

For a proof of survival at the stated large lengths it would suffice to obtain a higher-abc estimate on these particular lists with degree $\le q-1$ and multiplicative constant at most $q!/4^q$ at exponent 1.01, or with the slack in (1). No such estimate is proved here. The remaining finite range would also need coverage. A general bound with these constants should be treated skeptically in view of the [binomial obstruction](toggles.md).

## 4. Why even this degree guarantee needs special arithmetic

There is a counterexample to a uniform version with the same $q-1$ degree allowance and height constants over all positive integer summands. Let $m=4M$, $A=2^{\lceil10\log m\rceil}$, and take
$$
 U_i=\binom mi A^i,\qquad \sum_{i=0}^m U_i=(1+A)^m .
$$
Keep $U_0=1$ fixed. Group $U_1,\ldots,U_m$ in consecutive fours. Each four has three possible splits into two positive consecutive sums. There are $q=2M+1$ after splitting. Each ratio $U_{i+1}/U_i$ is at least $A/m$ and its 2-adic valuation is at least $\lceil10\log m\rceil-\log m$. Thus the valuation of each interval sum is that of its first entry. All entries are distinct in any configuration, all pair sums have distinct valuations and
the right part in every split has valuation at least three greater than its pair sum. By the lemma, permutations and choices escape every homogeneous polynomial of degree at most $q-1$.

For a resulting group from $i$ to $i+d$, $0\le d\le2$, divide its sum by $U_i$ and clear the denominator $(i+1)\cdots(i+d)$. The numerator is at most $(d+1)(mA)^d$. All primes from $U_i$ are at most $m$, and the denominator cannot introduce a new prime in the resulting integer. There are exactly two internal adjacencies per four, so the sum of $d$ over the groups is $m/2$. The fixed 1 ensures gcd one. Including the prime factors of $1+A$ gives
$$
 \log R_*\le m\log m+\log(1+A)+(m/2)\log(mA)+O(m)
 \le (6.5+o(1))m\log m.
$$
By contrast $\log H_*\ge10m\log m$ and $\log(q!/4^q)\le(.5+o(1))m\log m$. Thus even a degree-$q-1$ exceptional polynomial cannot rescue the proposed universal bound. The distinguishing constraint still available in the Antihydra family is the exact diagonal $2^i3^{J-i}$ with binary coefficients and a prescribed seed. This example does not contradict SharpHigherABC, which allows a larger degree or constant.

[Exact checks](check_three_splits.py) cover the predicted determinant valuations on 218 subsets of pairs made from actual orbit data, distinctness on 6,561 lists, and the full symmetric evaluation ranks modulo 1,000,003 for $q=3,5,7,9,11,13$. The test uses small illustrative chunks. It does not simulate a first failure of 7 or test the very large analytic threshold.
