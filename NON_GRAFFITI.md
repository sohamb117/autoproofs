# Three conjectures on digit rearrangements and reverse multiplication

November 28, 2026. Statements, proof outlines, and a public-literature search record. The Lean files in this project contain the full proofs.

## 1. The binary second Kaprekar routine

Fix a width $w$ and keep leading zeros. From the distinct rearrangements of a binary word, subtract the second smallest from the second largest. A word containing both digits has a second rearrangement. A constant word has only one. This is the domain used here and in the authors’ binary experiment.

**Theorem (Takahashi et al., Conjecture 8).** For every $m\ge3$ and every nonconstant starting word, the eventual behavior depends only on the width.

| Width | Eventual orbit |
|---|---|
| $2m$ | The fixed point $2^{2m}-3\cdot 2^m+1$ |
| $2m+1$ | The exact two-cycle with values $2^{2m+1}-7\cdot2^m+2^{m-2}+1$ and $2^{2m+1}-7\cdot2^m+10\cdot2^{m-2}+1$ |

For example, at width six every orbit reaches 41. At width seven every orbit reaches $75\leftrightarrow93$. In both examples the values are written in decimal.

**Proof.** Let the word have $p$ ones and $q$ zeros. Among the integers with $p$ ones, the smallest is $2^p-1$. Moving its leftmost one one place to the left gives the second smallest, $S_p=2^p-1+2^{p-1}$. The Lean proof shows inductively that every other value of weight $p$ is at least $S_p$. Complementation reverses the ordering and interchanges $p$ and $q$, so the second largest is $2^w-1-S_q$. Their difference is

$$
D(p,q)=2^w+1-3(2^{p-1}+2^{q-1}).
$$

Put $a=\min(p,q)$ and $b=\max(p,q)$. The number of ones after a subtraction is as follows. Each entry follows by writing $D(a,b)$ in binary and counting bits. The four cases cover all widths here.

| Current counts | Number of ones after the subtraction |
|---|---|
| $a=1$ | $b-2$ |
| $2\le a$ and $a+2\le b$ | $b-1$ |
| $a=b$ | $a$ |
| $b=a+1$ | $a+2$ |

For instance, in the separated case put $P=2^{a-1}$, $Q=2^{b-a}$ and $R=2^{b-1}$. Then $D=4(P-1)R+((Q-3)P+1)$ with the parenthesized remainder below $R$. The two blocks have $a-1$ and $b-a$ ones, respectively. This gives $b-1$.

When the minority count is one, it jumps to three. At each other unbalanced step with $b-a\ge2$, the minority count increases by one. Thus it reaches $m=\lfloor w/2\rfloor$. At even width the counts then stay $(m,m)$, which gives the stated fixed point. At odd width the unordered counts alternate between $(m,m+1)$ and $(m-1,m+2)$. Substituting both into $D$ gives the displayed cycle. The two values have different numbers of ones, so its period is exactly two.

The Lean entry points are `Autoproofs.BinaryKaprekar.permutation_even` and `permutation_odd` in `Autoproofs/KaprekarRanks.lean`. Each step of the orbit is specified there by the actual two order statistics. The auxiliary theorem `rank_step_iff` proves that their difference uniquely determines the update. The fixed-width integer range is $0<x<2^w-1$.

**Prior work.** Takahashi et al. posed both parts in 2023 and reported computations for widths six through nine. Katayama’s 2025 Theorem 6.2 already identifies the even-width binary fixed point. The claims established here include attraction from every valid start at every even width and the explicit globally attracting cycle at every odd width. Searches for the paper title, authors, second-largest and second-smallest rearrangements, “binary second Kaprekar routine,” and the fixed-point and cycle formulas located no earlier general convergence proof. Sources checked through November 28, 2026. [Takahashi et al., §3.2](https://www.parabola.unsw.edu.au/sites/default/files/2024-02/vol59_no3_4.pdf) · [Authors’ program](https://github.com/Shoei256/Curious-Properties-of-Iterative-Sequences-programs/blob/main/Kaprekar/base2.py) · [Katayama, §6](https://www-math.st.tokushima-u.ac.jp/journal/2025/2025-1.pdf).

## 2. Kendrick’s Conjecture 39

A base-$g$ reverse multiple is a positive integer whose digits appear in reverse order upon multiplication by $k$. Its Young graph records the possible carry pairs as multiplication proceeds from the two ends toward the middle. An edge from $(u,v)$ to $(s,t)$ requires digits $x,y$ satisfying

$$
ky+v=x+gt, \qquad kx+s=y+gu.
$$

Carries are in $[0,k-1]$ and digits in $[0,g-1]$. A separate starting vertex uses carry values $(0,0)$ and requires nonzero outer digits. An even pivot has equal carries. An odd pivot has a directed edge to its transposed carry pair. The graph retains the reachable vertices that can reach a pivot. Kendrick’s isomorphisms preserve adjacency in both directions and preserve each type of pivot.

**Theorem.** For every integer $n\ge3$,

$$
Y(n^2-1,n^2-n-1)\cong Y(8,5).
$$

**Proof.** Write $A=n-2$, $B=n(n-2)$ and $C=A+B$. The proposed graph consists of the starting vertex and eight carry pairs. The table gives every successor.

| Source | Successors |
|---|---|
| start | $(0,B)$ |
| $(0,0)$ or $(B,0)$ | $(0,0)$ and $(0,B)$ |
| $(0,B)$ or $(B,B)$ | $(A,A)$ and $(A,C)$ |
| $(A,A)$ or $(C,A)$ | $(B,0)$ and $(B,B)$ |
| $(C,C)$ or $(A,C)$ | $(C,A)$ and $(C,C)$ |

To prove exhaustiveness, compare two solutions for a fixed source. Eliminating the digits and using $k^2-1=gB$ shows that $g$ divides the difference of the first output carries. Both carries lie in $[0,k-1]$ and $k<g$, so they agree. The other two output carries differ by a multiple of $B$ since $k^2\equiv1\pmod B$. The bound $k\le2B$ leaves at most two choices per source. The digit equations verify every edge in the table. At the start the putative zero output requires zero outer digits and is excluded. All nine vertices are reached and can reach an even pivot. Equality of carries and the edges to transposed pairs give the same pivot types for every $n$. Specializing to $n=3$ gives $Y(8,5)$.

Lean entry point: `Autoproofs.Young39.conjecture39` in `Autoproofs/Young39.lean`.

## 3. Kendrick’s Conjecture 41

**Theorem.** For every integer $n\ge2$,

$$
Y(30n+17,25n+14)\cong Y(36,10).
$$

**Proof.** Set $g=30n+17$ and $k=25n+14$. The following table is the explicit isomorphism. The row names also specify all directed edges. Write $H',I',J'$ for the transposes of $H,I,J$, respectively. The start and $Z$ are distinct vertices.

| Name | Carry pair in the family | Carry pair in $Y(36,10)$ | Successors |
|---|---|---|---|
| start | start | start | $H$ |
| $H$ | $(5n-3,25n+9)$ | $(9,8)$ | $I$ |
| $I$ | $(10n+12,20n+18)$ | $(1,4)$ | $J$ |
| $J$ | $(5n-5,15n+1)$ | $(5,8)$ | $P$ |
| $P$ | $(4,20n+16)$ | $(1,0)$ | $Q,T$ |
| $Q$ | $(20n+16,4)$ | $(0,1)$ | $J'$ |
| $T$ | $(25n+13,25n+13)$ | $(9,9)$ | $Q,T$ |
| $J'$ | $(15n+1,5n-5)$ | $(8,5)$ | $I'$ |
| $I'$ | $(20n+18,10n+12)$ | $(4,1)$ | $H'$ |
| $H'$ | $(25n+9,5n-3)$ | $(8,9)$ | $Z,H$ |
| $Z$ | $(0,0)$ | $(0,0)$ | $Z,H$ |

The central step rules out all missing edges simultaneously for arbitrarily large $n$. Fix one source and one solution of its digit equations. For a second solution, write $\Delta s,\Delta t,\Delta y$ for the differences of its output carries and its right-hand digit. Put $i=5\Delta y-6\Delta t$ and $j=(30n+11)\Delta t-(25n+9)\Delta y$. The column equations give

$$
(\Delta s,\Delta t)=i(5n-3,25n+9)+j(25n+20,5).
$$

The basis determinant is $-(k^2-1)$. If $D=k^2-1$, inversion gives $Di=(25n+20)\Delta t-5\Delta s$ and $Dj=(25n+9)\Delta s-(5n-3)\Delta t$. Since $|\Delta s|,|\Delta t|<k$, both right sides have magnitude less than $2D$ for $n\ge2$. Thus $i,j\in\{-1,0,1\}$. Checking those nine offsets against the carry bounds gives exactly the family column of successors, including the outer-digit restriction at the start. Concrete digit witnesses prove all the listed edges exist. The fixed reference graph follows from the same column equations with $g=36$ and $k=10$. Every row is reachable and can reach $T$ or $Z$, both even pivots. The row correspondence preserves equality of the two carries and edges to their transposes. This proves the required isomorphism of the trimmed graphs, including their pivots.

Lean entry point: `Autoproofs.Young41.conjecture41` in `Autoproofs/Young41.lean`. The shared definitions are in `Autoproofs/Young.lean`.

**Prior work on both Young-graph families.** Kendrick posed these two numbered conjectures after computing isomorphism classes through base 336. The paper also proves two earlier conjectures of Sloane about different families. Holt’s 2016 paper cites Kendrick’s further isomorphism conjectures and uses the alternative convention of writing the multiplier before the base. Searches using both conventions, both reference graphs, the exact parameter formulas, the conjecture numbers, and “palintiples” located no earlier proof of either uniform isomorphism. The search covers publicly findable work through November 28, 2026. Unindexed and unpublished proofs remain possible. [Kendrick, §§2–3 and 6.1](https://cs.uwaterloo.ca/journals/JIS/VOL18/Kendrick/ken1.pdf) · [Holt, introduction and discussion](https://math.colgate.edu/~integers/q27/q27.pdf).
