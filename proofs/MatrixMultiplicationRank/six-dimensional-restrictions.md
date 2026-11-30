# A rank bound for every six-dimensional subspace of 3×3 matrices

Let H be any six-dimensional complex subspace of 3×3 matrices and m≥1. Write R(H,m) for the ordinary tensor rank of (C,T)↦TC, with C∈H and T an m-by-three matrix. Then

    2 R(H,m) ≥ 9m.

In particular, every such restriction on three rows needs at least **fourteen products**. For a length-r rational or complex square formula, at most r−14 coefficient matrices of any one axis can lie in any three-dimensional linear subspace. At length 22 the maximum allowed by this bound is **eight**. The fourteen-product equality can be excluded separately; the exact minimum on three rows is fifteen, and at length 22 the resulting occupancy bound is seven. [Proof of the exact minimum](six-space-minimum.md)

All statements for rational decompositions follow by complex scalar extension, which preserves the dimension of a rational subspace and does not increase tensor rank.

## Removing a column of the output

Write H⊂Hom(V,W), where both spaces have dimension three, and take the annihilator K=H⊥⊂Hom(W,V) under the trace pairing. Thus dim K=3. For w∈V nonzero put H_w={C∈H:Cw=0}. If Hw≠0, the column (TC)w spans an m-dimensional output space. Pick m output factors projecting independently onto this column. Subtract a linear function of the column from all the other output components to kill these m factors. Restrict now to H_w, where this column vanishes. It follows that

    R(H,m) ≥ m + R(H_w,m).

The restricted space H_w consists of three-by-two matrices after choosing a basis of V/⟨w⟩. A matrix space acting on m rows has the same rank as the same space acting on m columns from the other side. In the trace tensor, exchanging the two unconstrained vector-list factors transposes each slice. This identifies the previously established rectangular restriction bounds with the convention used here. [Substitution](DirectSumSubstitution.lean) · [Three-by-two restrictions](three-dimensional-quotients.md)

If K contains a rank-one matrix wμ, every C∈H satisfies μ(Cw)=0. Consequently dim H_w≥4. A four-dimensional space of three-by-two matrices costs at least ⌈7m/2⌉. If its images span the three-space, the stronger bound is 4m; otherwise it is the whole space into a two-plane and the rectangular bound is ⌈7m/2⌉. Thus Hw≠0 gives the theorem. If Hw=0, the six-dimensional H is the entire three-by-two rectangle. A full rectangle also costs at least m+⌈7m/2⌉: use the multiplication on m columns, eliminate m factors using the first output row, then set the first row of the three-by-two input to zero. What remains is unrestricted two-by-two multiplication on m columns. [Four-dimensional restriction argument](hyperplane-cuts.md) · [Ivanov's all-m rectangular lower bound, Corollary on the 2×2×m format](https://github.com/AIV5/mmrank21/blob/bcb9b1d3cfb03a7286d5494b4a1fdafe027d2777/docs/proof-notes/rank21-en.tex)

## The evaluation matrices of a rank-one-free annihilator

Assume henceforth that K contains no rank-one matrix. For every w≠0 we have Hw=W; otherwise some nonzero μ annihilating Hw gives wμ∈K. Thus dim H_w=3 for every projective point w. If 2R(H,m)<9m, the elimination bound gives R(H_w,m)<7m/2<4m. The three-dimensional rectangular classification forces **every H_w to have a rank-one basis**. [Rank 3m versus 4m](three-dimensional-quotients.md)

For λ∈V* define Q(λ):W→K* by

    (Q(λ)x)(k) = λ(kx).

The map λ↦Q(λ) is injective: a nonzero λ in its kernel puts the images of every k∈K in the plane ker λ. Every three-dimensional subspace of two-by-three matrices contains a rank-one matrix over ℂ. Indeed, parameterize its two rows by three-by-three matrices L₀,L₁ on a three-dimensional parameter space. The homogeneous binary cubic det(sL₀+tL₁) has a projective zero, including when it vanishes identically. At that point a nonzero parameter gives dependent rows, hence a rank-one matrix. The same holds after transposition.

The image space of Q has full row and column support. A common kernel vector x∈W would make every k vanish on x, again placing K in a three-by-two rectangle. A common left annihilator k∈K would have λ(kx)=0 for all λ,x, forcing k=0.

Suppose some Q₀=Q(λ₀) is invertible. For any λ₁ independent of λ₀ let w span the common kernel in V of these two covectors. All maps killing w are uniquely C=xλ₀+yλ₁. Their membership in H is equivalent to

    Q₀ x + Q(λ₁)y = 0.

Therefore H_w is the graph x=−Q₀⁻¹Q(λ₁)y. Its rank-one elements are exactly those with nonzero y an eigenvector of Q₀⁻¹Q(λ₁), since x,y must be dependent. The basis property proves that this matrix is diagonalizable. Scalar multiples of λ₀ also give diagonalizable matrices. Hence the entire complex space Q₀⁻¹Q(V*) consists of diagonalizable matrices. Kato's Motzkin–Taussky theorem on every pairwise pencil makes the space commuting; it is simultaneously diagonalizable. In the resulting independent bases of W and K*, Q(λ) is diagonal with three linear functionals of λ on its diagonal, each nonzero at λ₀. Taking any one row shows that its dual basis element k∈K has rank one as a map W→V. This contradicts the defining assumption on K. [Kato, Chapter II, §2.6, Theorems 2.6–2.7](https://www.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf#page=108)

## The singular case reduces to symmetric matrices

If all Q(λ) are singular, the full-support singular-three-space classification gives two cases. In the compression case, Q(λ) maps a fixed two-plane P⊂W into a fixed line in K* for all λ. For a nonzero k∈K annihilating that line, λ(kx)=0 for every λ and every x∈P. This makes k a rank-one matrix. [Elementary classification](symmetric-witness.md)

In the remaining case Q is equivalent to the alternating three-by-three matrix space. Its three-way coefficient tensor is therefore equivalent, by independent changes on the three index spaces, to the alternating symbol ε. Reading the parameter as k instead of λ only permutes tensor axes; the alternating symbol is invariant up to sign under any such permutation. Thus K itself is equivalent to the alternating matrix space. Its trace annihilator H is equivalent to the space of symmetric three-by-three matrices.

Use the six standard symmetric coefficient matrices S₀,…,S₅ in lexicographic upper-triangular order. For one unconstrained column, the second Koszul flattening has 45 input coordinates (a two-subset of six and one of three column coordinates) and 60 output coordinates (a three-subset and one of three row coordinates). For an ordered triple a<b<c, the nonzero blocks in its row are Sₐ on pair (b,c), −Sᵦ on (a,c) and S𝚌 on (a,b). The Lean file gives 45 selected rows and a sparse integer inverse for the square minor. All 2,025 entries of the product with that inverse equal the identity, checked without axioms. The full matrix therefore has rank 45. [Integer certificate](SixDimensionalRestriction.lean)

For m independent columns the flattening has m identical diagonal blocks, hence rank 45m. A single simple tensor contributes rank at most ten: wedging an exterior two-vector with a nonzero vector on a six-space has rank C(5,2)=10, and the other two factors give a map of rank at most one. Subadditivity of matrix rank gives 45m≤10R(H,m). This is precisely the claimed bound and contradicts the strict contrary assumption.

## Equality at fourteen on three rows

If R(H,3)=14, either H is equivalent to the symmetric matrix space or it contains the entire four-dimensional block Hom(V/⟨w⟩,P) for a line ⟨w⟩ and a plane P⊂W. Indeed, when K is rank-one-free, the three outputs eliminated at w leave at most eleven terms. This still forces every three-dimensional H_w to have a rank-one basis, and the argument above gives the symmetric space. When K contains a rank-one wμ, either Hw=0, which makes H a full rank-fifteen rectangular space, or dim H_w≥4. In the latter case H_w cannot have full image support: otherwise four of its dimensions with full image support can be selected and already cost twelve terms, giving at least fifteen before the elimination. Thus H_w maps into a plane and is the full four-dimensional block there. [Rectangular rank fifteen](hyperplane-cuts.md)

## Consequence for coefficient lists

Fix any three-dimensional coefficient space K in a square formula and restrict its physical input to its six-dimensional annihilator. Every term having its coefficient in K vanishes. The lower bound leaves at least fourteen other terms. At length 22, if eight terms belong to such a space then the physical restriction has rank exactly fourteen and satisfies the preceding equality condition. This argument applies on each cyclic axis, with no condition on how many rank-one matrices K contains. It also rules out a full symmetric nine-term witness whose nine original third coefficients span only three dimensions, including the case where the third coefficients are proportional within each of the three triples. [Nine-term witness classification](symmetric-witness.md)

Lean 4.19 verifies the integer minor, the graph-to-eigenvector spanning step and the numerical three-row bound from the flattening inequality. The elimination, identifications of physical matrix spaces, and the use of the cited rectangular and pencil results are proved in the text. The bound does not force a dimension-three concentration in an unrestricted list of 22 coefficients.
