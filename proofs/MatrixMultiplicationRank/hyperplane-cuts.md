# Four deletions and five-term crossing sets

Let an exact rational or complex formula for 3×3 matrix multiplication have length at most 22, with zero products omitted. For every line or plane in each of the three index spaces, **at least five terms cross the subspace**. In the associated directed graph, deleting any four vertices leaves diameter at most three. If exactly five cross, eleven other products must give an optimal 2×2-by-2×3 multiplication formula after restriction. The following arguments use ordinary tensor rank throughout.

## The two rectangular inputs

The full rectangular tensor ⟨3,2,3⟩ has rank 15. The lower bound follows by substituting m=3 in the all-field strict bound 5r>24m. The singleton rectangle ⟨1,3,3⟩ has rank nine by flattening. Their sum strengthens the constant in the independent-cut and crossing inequalities to 24. In particular a nonidentity pointwise projective symmetry now requires at least 24 products. The minimum is attained by adjoining an optimal length-15 rectangular formula to a disjoint singleton block. The other exceptional shapes in the weight-block proof give 19+7=26 and 15+11=26. The rectangular upper bounds and the equality R(⟨2,2,m⟩)=⌈7m/2⌉ are also used below. [Yang, rectangular lower bounds](https://arxiv.org/abs/2609.14393) · [Strict bound, formal source](https://github.com/fallnlove/mm325_proof/blob/759cf4a8524d4212e7832046204c90b9361ba2bb/MatrixMultiplicationLowerBound25.lean) · [Shitov, rectangular ranks](https://www.researchgate.net/publication/413758894_Determining_the_tensor_rank_of_2_2_m_matrix_multiplication_with_GPT-56_Sol) · [Weight-block argument](pointwise-stabilizer.md)

## Restricting the first matrix to a hyperplane

For a subspace H of 3×2 matrices, let R(H,m) be the rank of the map (X,Y)↦XY for X∈H and Y an arbitrary 2×m matrix. Every hyperplane H satisfies 2R(H,m)≥9m. It suffices to work over the complex numbers, since scalar extension can only decrease rank.

If a normal to H has rank one, changes of basis give X₁₁=0. The first output row is the product of the scalar a=X₁₂ with the second row of Y. Its m-dimensional output projection is surjective on the linear span of products. Choose m output factors with independent such projections. Subtract a linear function of the first output row from the other two output rows to eliminate the selected factors. On a=0 the subtracted row vanishes and the remaining two rows are full 2×2-by-2×m multiplication. Thus R(H,m)≥m+⌈7m/2⌉. [Substitution lemma](DirectSumSubstitution.lean)

For a rank-two normal take H given by X₁₁+X₂₂=0. Its rank-one matrices include uvᵀ with u=(-sb,b,c)ᵀ and v=(1,s)ᵀ. Their five independent coordinate polynomials b,sb,s²b,c,sc show that the family spans H. The parameter space is irreducible, so choose a point where every nonzero first factor of a given algorithm evaluates nontrivially. Absorb these evaluations into its output factors. In a basis with vᵀ=(1,0), use m-dimensional row spaces of Y to define the maps below. There is w independent of u with wvᵀ∈H, as the permitted w form a plane. There is also M∈H with second column u. Indeed the normal has rank two, so its first-column functional is nonzero and the first column of M can solve the one remaining constraint.

Let E be the r-dimensional term coordinate space, let O map its coordinate vectors to the normalized output factors, and let P,Q map a row of Y into E by evaluating the second factors on the first and second input rows, respectively. The map O surjects onto all 3m output coordinates. To see this, the span of the column images of H is the whole three-space (a plane would contain at most four dimensions of matrices), and the columns of Y can be varied separately. Let S and D be the diagonal evaluations of the normalized first factors at wvᵀ and M. Writing u⊗x and w⊗x for matrices, exactness gives

    OQ = OSQ = 0,   OP(x) = ODQ(x) = u⊗x,   OSP(x) = w⊗x.

In particular Q is injective. Put K=ker O and L=im Q, so dim(K/L)=r−4m. Consider the map

    x ↦ (SQx mod L, (DQx−Px) mod L)    into (K/L)².

If this pair vanishes, write SQx=Qy and DQx=Px+Qz. Since S,D commute, applying O to SDQx gives w⊗x=u⊗y, which forces x=0. Thus m≤2(r−4m), as required. In particular two proportional first-factor directions in a 15-term formula for ⟨3,2,3⟩ are impossible. Their common kernel hyperplane would have an algorithm of length at most 13, but its rank is at least 14. The same applies on the other six-dimensional axis.

## A cut with a quotient rectangle

Use Aₜ:Y→X, Bₜ:Z→Y and Cₜ:X→Z. Take a line U⊂X and a complement V. Write aₜ=πᵥAₜ, cₜ=Cₜ|ᵤ and D={t : aₜ≠0 and cₜ≠0}. Let n=|D|, P₀=span{aₜ : t∈D}, d=dim P₀, and e=dim span{cₜ : t∈D}. The off-diagonal equation bounds p=dim span{Bₜ⊗cₜ} by n−d and q=dim span{aₜ⊗Bₜ} by n−e. Compressing each diagonal block by its associated spanning pairs gives 24≤r−n+p+q≤r+n−d−e. [Pair compression and definitions](independent-cuts.md)

Every noncrossing term serves at most one diagonal block. On the singleton diagonal, at least 9−p noncrossing terms are active. Restrict the other diagonal rectangle to the first inputs H=P₀⊥, annihilating all the crossing factors. Under the trace pairing these inputs are 3×2 matrices, and cyclic symmetry identifies the restricted tensor with R(H,3). Thus at least R(H,3) other noncrossing terms are active. Adding these counts and the n crossing terms gives

    r ≥ n + 9 − p + R(H,3) ≥ 9 + d + R(H,3).

If d=0 the right hand side is 24. If d=1 the hyperplane bound makes it at least 24 again. Thus d≥2 and e≥1. The pair inequality gives n≥24−r+d+e≥5. For a plane U, exchange X with its dual and transpose and interchange the endpoint factors. The annihilator U⊥ is a line with the same crossing indices. Cyclic permutation handles the other two index spaces.

After any four deletions every proper nonzero subspace retains a crossing term. Begin at any surviving vertex and span the first-factor images reachable in at most k edges, where u→t means CₜAᵤ≠0. Each proper nonzero span grows strictly in the next step, because a surviving crossing term detects an already reached image and contributes an image outside the span. The three-dimensional index space consequently gives a path of length at most three between any two surviving vertices. [Reachability proof](ReachableImages.lean)

## When exactly five terms cross

For a line with n=5 the inequalities force r=22, d=2, e=1, p=3 and q=4. The small block requires at least six noncrossing products and the large block requires at least eleven. The seventeen noncrossing terms therefore split exactly six and eleven, and H=P₀⊥ has an algorithm with at most eleven terms.

Here is the codimension-two restriction needed to interpret those eleven terms. Suppose H⊂M₃,₂ has dimension four and its images span the three-dimensional output space. Then R(H,m)≥4m. Write the two-dimensional normal space as a pencil using the entrywise pairing. If that pencil contains a rank-one matrix, arrange X₁₁=0. Some X₁₂ must be nonzero by full output support. Substituting away the m first-row coordinates as above leaves a three-dimensional subspace in M₂,₂. Every such hyperplane has rank at least 3m. A rank-one normal gives the same row substitution followed by a full singleton row of rank 2m. For a rank-two normal take the trace-zero hyperplane. Its rank-one conic spans it, as seen from the three polynomials 1,s,s² in (-s,1)ᵀ(1,s). A generic rank-one evaluation normalizes all first factors, its image has dimension m, and its unused input row injects into the kernel of the output map. Indeed its outputs vanish on that row, while the full hyperplane contains an invertible matrix that detects the row. The output map surjects onto 2m coordinates. This gives length at least 3m.

If every nonzero matrix in the normal pencil has rank two, choose basis N₁,N₂ of that pencil. For every nonzero v=(s,t)ᵀ, N₁v and N₂v are independent. The three homogeneous quadratic entries of u(v)=(N₁v)×(N₂v) have no common projective zero. The rank-one matrices u(v)vᵀ lie in H and span it. Indeed, if the quadratics span all quadratics, multiplying by s,t spans all cubics. If they span a plane, two basis quadratics are coprime and have no linear syzygy, so their four products by s,t again span all cubics. A one-dimensional span would have a common zero. The four-dimensional coordinate span gives the asserted matrix span. Choose a generic rank-one point to normalize every first factor. Its unused input row injects into the kernel of the output map: a four-dimensional H cannot annihilate the same nonzero vector in the two-dimensional domain, since that matrix space has dimension three. Surjectivity onto 3m coordinates then gives length at least 4m.

It follows that at m=3 an eleven-product restriction must have output support of dimension at most two. Dimension four forces H to consist of **all** matrices into a fixed plane. Its normal space P₀ therefore consists of the maps v nᵀ from Y to V for one common nonzero covector n and arbitrary v∈V. All five crossing first factors have this common right covector after projection. Their restricted last factors are proportional (e=1), and their middle factors span a three-dimensional space (p=3). The eleven noncrossing large-block terms restrict to an optimal ⟨2,2,3⟩ formula, by its rank 11.

The hyperplane geometry, the codimension-two classification and their assembly into the graph theorem are proved in this note. These restrictions neither construct a length-22 formula nor eliminate all such formulas.
