# Mixed products in arbitrary matrix multiplication formulas

Let \(A_i,B_i,C_i\) be the coefficient matrices of an exact trilinear formula for square \(n\times n\) matrix multiplication over a field. All three factor lists are arbitrary. Write \(K_A\) for the block matrix indexed by products, with \(n\times n\) blocks

\[
(K_A)_{ij}=\delta_{ij}A_i-A_i B_j C_i A_j.
\]

Then

\[
\operatorname{rank}K_A+n^3=\sum_i\operatorname{rank} A_i.
\]

The two cyclic permutations give the corresponding identities on the other axes. In particular, rank sum \(n^3+1\) forces every two-by-two minor of the entire mixed block matrix to vanish. [Lean 4.19 proof](StructuralDefect.lean)

## A conditional lower bound

Call an axis saturated when its rank sum is \(n^3\). In a saturated axis every individual product satisfies \(A_i B_i C_i A_i=A_i\), and all mixed products \(A_i B_j C_i A_j\) with \(i\ne j\) vanish. Thus each of \(B_i,C_i\) has rank at least that of \(A_i\).

**For \(3\times3\) multiplication, a saturated axis with an invertible coefficient requires at least 25 products.** Suppose \(A_i\) is invertible. Then both \(B_i\) and \(C_i\) are invertible. For every \(j\ne i\), the vanishing of \(A_i B_j C_i A_j\) gives \(\operatorname{rank} B_j+\operatorname{rank} A_j\le3\). Since \(\operatorname{rank} B_j\ge\operatorname{rank} A_j\), all the remaining coefficients have rank at most one. They must supply rank sum 24.

Consequently, in any 22-product formula with all terms nonzero, each saturated axis consists of **17 rank-one and five rank-two matrices**. The same argument permits a 23-product saturated axis with 19 rank-one and four rank-two matrices. That signature occurs on axis zero of Perminov source 19,889. The condition that at least one axis is saturated has not been proved for arbitrary 22-product formulas. The argument also leaves the five-rank-two configuration open.

## Proof of the rank identity

Use the convention
\(\sum_t (A_t)_{xy}(B_t)_{pq}(C_t)_{rs}=\delta_{yp}\delta_{qr}\delta_{sx}\).
Let \(D\) be the block diagonal matrix of the \(A_i\). Define rectangular matrices with a middle index indexed by triples,

\[
U_{(x,i),(p,q,\mu)}=\delta_{xp}(C_i)_{\mu q},
\qquad
V_{(p,q,\mu),(y,j)}=\delta_{qy}(B_j)_{p\mu}.
\]

The coefficient identities give \(VDU=I_{n^3}\). The \((i,j)\) block of \(UV\) is \(B_j C_i\), so \(K_A=D-DUVD\). The map \(DUV\) projects onto \(\operatorname{im}DU\) along \(\ker V\). Restricted to \(\operatorname{im}D\), it splits that space as the direct sum of \(\operatorname{im}DU\) and \(\operatorname{im}K_A\). The first summand has dimension \(n^3\), because \(V\) is a left inverse to \(DU\).

The named Lean theorems are `defect_rank`, `saturated_products`, `at_least_twenty_five` and `saturated_signature` in namespace `TensorDefect`. Each was checked for an arbitrary field with only `propext`, `Classical.choice` and `Quot.sound`. As an independent coordinate check, exact rational arithmetic reproduced all 729 tensor coefficients for three intact known formulas and the three cyclic block ranks for each.

| Zero-based control | Rank sums on the three axes | Observed mixed block ranks |
| ---: | --- | --- |
| 0 | 31, 31, 31 | 4, 4, 4 |
| 2,265 | 31, 33, 28 | 4, 6, 1 |
| 19,889 | 27, 29, 29 | 0, 2, 2 |
