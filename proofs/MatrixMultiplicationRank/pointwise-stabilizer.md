# Pointwise symmetries of short matrix multiplication formulas

Every exact complex 3×3 matrix multiplication formula with at most 22 nonzero products has **trivial pointwise stabilizer** in \(G=\mathrm{PGL}_3^3\). Thus the subgroup preserving its unordered summands acts faithfully on their projective lines. The statement applies to every rational formula after extending scalars. It puts no condition on the ranks of the individual coefficient matrices or on their rank sums.

Here a summand line is the line of a tensor \(A_t\otimes B_t\otimes C_t\). A change of bases \((P,Q,R)\) acts by \((A,B,C)\mapsto(PAQ^{-1},QBR^{-1},RCP^{-1})\) on the three factor lines. This action preserves the multiplication tensor \(\sum_{i,j,k}E_{ij}\otimes E_{jk}\otimes E_{ki}\).

## From a symmetry to weight blocks

Suppose \((P,Q,R)\) fixes each summand line. It then preserves each of its three nonzero factor lines. The \(A_t\) span the nine-dimensional matrix space because the first flattening of the multiplication tensor has rank nine. Consequently the invertible linear map \(A\mapsto PAQ^{-1}\) is diagonalizable: it has a spanning set of eigenvectors. Take a complex eigenvector of \(Q^{-\mathsf T}\). On the invariant subspace obtained by tensoring its line with the first three-dimensional space, the map restricts to a nonzero scalar multiple of \(P\). Restrictions of diagonalizable operators to invariant subspaces are diagonalizable. Applying the same argument cyclically diagonalizes \(P,Q,R\), each on its own index space.

In the resulting bases write their eigenvalues as \(x_i,y_j,z_k\). Every factor of every term has a single weight. The three matrix units associated to an index triple have weights \(x_i/y_j,\ y_j/z_k,\ z_k/x_i\). Group terms by the ordered triple of factor weights. These triples belong to distinct tensor product subspaces, so the numbers of terms needed for the corresponding target tensors add. A weight triple with zero target contributes no lower bound.

For a fixed weight triple, the eigenvalue triples \((x,y,z)\) realizing it differ only by multiplication of all three values by a common scalar. Two distinct realizations therefore differ in all three eigenvalues. Each realization contributes an ordinary rectangular multiplication tensor \(\langle m_x,m_y,m_z\rangle\), where \(m_x,m_y,m_z\) are the respective eigenvalue multiplicities. Inside this weight block the resulting rectangular tensors form a direct sum: their input, intermediate and output coordinate-pair spaces are disjoint on every axis. The paper proof uses only ratios in an abelian group; finite-order symmetries are included. [Common-shift lemma](WeightBlocks.lean)

## Removing rectangular summands with a singleton dimension

For trilinear tensors on disjoint spaces, let \(S\oplus T\) be a direct sum, and let \(d\) be the rank of the first flattening of \(S\). Then

\[
R(S\oplus T)\ \ge\ d+R(T).
\]

Restrict the first space of \(S\) to its \(d\)-dimensional support. From any decomposition of the direct sum choose \(d\) terms whose first factors project to a basis there. Their first factors span a graph over that basis. Project the whole first space onto the first space of \(T\) along this graph, and restrict the second and third spaces to the coordinates of \(T\). These operations preserve \(T\), kill \(S\) and remove the chosen terms. The remaining products give a decomposition of \(T\). This argument works on any of the three axes. [Kernel-checked substitution](DirectSumSubstitution.lean)

A rectangle with one index dimension equal to one has rank equal to its volume \(m_xm_ym_z\): its largest flattening has that rank, and the matrix-unit formula attains it. Such a rectangle therefore adds its full volume to the ordinary rank of a direct sum with any other tensor. This is the only direct-sum additivity needed here.

A list of three eigenvalues contains at most one value of multiplicity at least two. Hence, across all weight blocks, at most one rectangle has all three dimensions at least two. The rectangles partition the 27 index triples. If there is no exceptional rectangle, every homogeneous decomposition uses at least 27 products. Otherwise let its dimensions be \((a,b,c)\). Removing all the other rectangles gives the sharp minimum

\[
27-abc+R(\langle a,b,c\rangle).
\]

The matching upper construction uses matrix units outside the exceptional rectangle and an optimal formula inside it; every resulting term has a single weight on each axis. If \(P,Q,R\) are all scalar they represent the identity in \(G\). For any other element the complete list of exceptional shapes, up to permuting the index spaces, is as follows.

| Exceptional shape | Volume outside the rectangle | Lower bound inside | Total lower bound |
|---|---:|---:|---:|
| \((2,2,2)\) | 19 | 7 | 26 |
| \((2,2,3)\) | 15 | 10 | 25 |
| \((2,3,3)\) | 9 | 14 | 23 |

The three inside bounds follow from the complex border ranks, which also lower-bound ordinary rank. These are external theorems of Conner, Harper and Landsberg. The integer 14 in the last row is a lower bound on ordinary rank; the proof uses their equality for border rank. [Published paper](https://doi.org/10.1017/fmp.2023.14) · [Author preprint](https://arxiv.org/abs/1911.07981)

## Consequences for a putative 22-product formula

The lower bounds rule out every nonidentity element fixing all the summand lines. The unordered stabilizer consequently embeds in a permutation group on at most 22 objects, and the change-of-basis orbit has dimension 24. For ordered, individually scaled rank-one tensors the same dimension bound holds, since their stabilizer is contained in the stabilizer of their lines. On the smooth space of 22 nonzero rank-one summands, of dimension \(22(3\cdot9-2)=550\), the Jacobian of the sum map therefore has rank at most 526 at an exact formula. The tangent directions to the orbit lie in the kernel.

There is also a small linear test on any proposed factor list. Write \(X,Y,Z\) for infinitesimal changes of basis modulo scalars. Require \(XA_t-A_tY\in\langle A_t\rangle\) and the cyclic analogues for all \(t\). In characteristic zero a nonzero solution exponentiates to a nonconstant pointwise symmetry, which has just been excluded. Thus every exact formula of length at most 22 has column rank 24 in this system. Rational candidate lists can be tested by rational elimination. The matrix-unit 27-product formula is a control with column rank 18 and pointwise stabilizer dimension six. Full column rank alone does not establish exactness. [Exact-arithmetic checker](stabilizer_rank.py)

At length 23, a nonidentity pointwise symmetry forces shape \((2,3,3)\). Only one of the three index spaces can then have a nonscalar transformation. The formula separates into a nine-product singleton block and a rectangular block of at most fourteen products. Conversely, a fourteen-product ordinary formula for \(\langle2,3,3\rangle\) gives such a 23-product formula by adjoining the nine singleton products. This equivalence concerns complex formulas.

## Verification and remaining gap

Lean 4.19 checked `remove_spanning_axis`, `common_shift_iff`, and `repeated_unique`. The first theorem explicitly eliminates a full flattening's worth of summands. The spectral argument, the assembly of the weight blocks, the use of the published small-format bounds and the stabilizer conclusion are proved in the text above. The proof supplies necessary conditions for every 22-product formula; an unrestricted rational construction or lower bound of 23 remains open here.
