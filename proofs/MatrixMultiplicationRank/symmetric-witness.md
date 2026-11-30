# Restrictions on a symmetric interpolation witness

Suppose an exact rational or complex 3×3 formula has a nonzero symmetric interpolation witness at a generic probe. Write G for its active indices and g for their number. If its physical tests have full column and row support, their three-dimensional space either becomes the full space of diagonal matrices after changing bases or requires **at least twelve active terms**. At the minimum g=9 in the diagonal case, the original formula contains three disjoint triples computing three rank-one tests. For a witness with column support two and row support three in a formula of length at most 22, the only possible support sizes are nine and ten. The 9-versus-12 gap also applies to every three-dimensional complex space of 3×3 matrices with full row and column support. [Two-probe bound](probe-incidence.md)

## An alternating coefficient identity

Use Aᵢ:Y→X, Bᵢ:Z→Y, Cᵢ:X→Z for the original coefficient matrices. At the probe η put vᵢ=Aᵢη. Write L(Cᵢ)=dᵢvᵢ and let C(u):Z→X denote the physical test dual to the functional uL, with u∈X*. Thus tr(CᵢC(u))=dᵢuvᵢ. On a first input T:X→Y the formula restricted to these tests reads

    T C(u) = Σᵢ∈G dᵢ (u vᵢ) tr(Aᵢ T) Bᵢ.

The coefficient slices of L are symmetric, so vC(u)=uC(v) for all covectors u,v. Taking T=yv for y∈Y and alternating gives

    Σᵢ∈G dᵢ [(Aᵢη) ∧ Aᵢ(·)] ⊗ Bᵢ = 0.

Let b be the dimension of the joint row support of the tests C(u). The target outputs T C(u) span a 3b-dimensional subspace. Indeed arbitrary T supplies a copy of every row of every C(u) on each of the three output rows independently. Putting the exterior-valued maps in the columns of a matrix W and the middle factors in the rows of another, the zero product yields

    dim span{(Aᵢη) ∧ Aᵢ(·) : i∈G} + 3b ≤ g.

The nonzero multipliers on G preserve the column rank of W. The coefficient identity follows in Lean directly from the exact coefficient equations and symmetry. The rank lemma is checked for every finite active index set. [Lean proof](SymmetricWitness.lean)

At equality g=3b, every Aᵢ on G has rank one. When g=3b+1 and b=3, all rank-two Aᵢ on G share both their image plane and their kernel line, and no active Aᵢ has rank three. To see this, all nonzero exterior maps are proportional. At a generic probe, a rank-three Aᵢ gives an exterior map of rank two with image vᵢ∧X; rank-two Aᵢ give exterior maps of rank one. If one Aᵢ is invertible, all other active first coefficients of rank greater than one are therefore invertible and have the same projected line ⟨vᵢ⟩. Choose η outside accidental proportionality loci of pairs of first coefficients. Then all these invertible Aᵢ are proportional. There are at least two because their exterior tensors cancel against nonzero Bᵢ. Their pairs vᵢ⊗Aᵢ are proportional as well. The ten pairs span at most nine dimensions, and they contain the output flattening of the restricted target, which has dimension nine. Every element of that target flattening has zero alternating projection by reciprocity. An invertible Aᵢ gives a pair with nonzero alternating projection, a contradiction.

For rank-two Aᵢ the image line of the exterior map is ∧²(im Aᵢ), determining the common image plane. Its kernel is the plane spanned by η and ker Aᵢ. Two different kernel lines could yield the same plane only if it contained η and both lines. Choose η outside the finitely many planes spanned by pairs of distinct rank-two kernel lines. This proves the assertion.

At a sufficiently generic probe the joint column support P of C(u) has dimension a=rank L, and all active Aᵢ map into P. This is Ivanov's stationary lemma. When a=2 and b=3, g≥9 by the output flattening. If the plane P contained eleven first coefficients in a formula of length at most 22, the supported physical test space from its internal rectangular quotient would consist of maps killing a fixed line in Z. Every C(u) is supported on G inside that plane, contradicting b=3. Thus the whole plane contains at most ten terms. At g=9 the active first factors all have rank one. At g=10 the rank-two factors have the common plane and kernel above. [Stationary lemma](https://github.com/AIV5/mmrank21/blob/bcb9b1d3cfb03a7286d5494b4a1fdafe027d2777/docs/proof-notes/rank21-en.tex) · [Eleven-term plane classification](occupancy.md)

## A full symmetric test space contains an invertible matrix

Extend scalars to ℂ. Suppose a=b=3. The three coordinates of q(u)=uC(u) are ternary quadrics. They are independent: a linear relation would give uC(u)z=0 identically for some nonzero z∈Z, and polarization would give vC(u)z=0 for all u,v, contrary to the row support assumption. Their Jacobian at u sends v to 2vC(u) by reciprocity.

If all C(u) were singular, the characteristic-zero Jacobian criterion would make the quadrics algebraically dependent. Their projective image would have irreducible closure of dimension at most one. Independence excludes both a point and a line. Pick two domain points with distinct defined images and restrict to the projective line joining them. Its image is nonconstant, hence dense in the same curve. The three restricted binary quadrics are independent, since an image contained in a line cannot be dense in that curve. They form a basis of binary quadrics. The curve is therefore a smooth conic. [Jacobian criterion, Theorem 2.17](https://eccc.weizmann.ac.il/report/2025/063/download/)

Change target coordinates to put the conic relation in the form q₀q₂=q₁². The qⱼ have no common nonconstant factor. A common linear factor could be canceled to give a map defined by three independent linear forms, whose image is the full projective plane. Unique factorization now makes q₀ and q₂ scalar multiples of squares of linear forms h and k, and q₁ a multiple of hk: a common irreducible factor of q₀ and q₂ would also divide q₁. Hence all quadrics involve only h and k. A nonzero v in their common kernel annihilates all their polarized forms, so vC(u)=0 for all u. This contradicts the full column support and proves invertibility of some C(u).

## An amplified regular pencil leaves a three-term gap

More generally let H be any complex subspace of n×n matrices containing an invertible member C₀. Consider (C,T)↦T C on H with m independent rows of T. Take m≥1. Its bilinear rank is exactly mn if all matrices of H C₀⁻¹ are simultaneously diagonalizable, and is at least m(n+1) otherwise.

The first conclusion follows from mn scalar products in diagonal bases and the rank mn slice at C₀. For the other case, some M∈H C₀⁻¹ must fail to be diagonalizable. Indeed a complex matrix space consisting of diagonalizable matrices is commuting: apply the Motzkin–Taussky theorem to the entire pencil of each pair, including the point at infinity. A commuting family of diagonalizable matrices is simultaneously diagonalizable. [Kato, Chapter II, §2.6, Theorems 2.6–2.7](https://www.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf#page=108)

Restrict to the pencil generated by I and this M. Its two slices on m rows are the identity of size mn and the block diagonal of m copies of Mᵀ. A nontrivial Jordan block at an eigenvalue λ of M repeats at least m times at the same eigenvalue. The regular pencil rank lower bound is therefore mn+m. This uses the rank of the entire pencil with its shared scalar inputs. [Sumi, Miyazaki and Sakata, Theorem 2.14](https://arxiv.org/pdf/0808.1167#page=6)

## Singular three-spaces with full row and column support

The same gap holds for *every* three-dimensional space H of 3×3 complex matrices with no common kernel and with images spanning the three-space. It remains to handle an H consisting entirely of singular matrices. There is a matrix of rank two: a linear space of matrices of rank at most one has either a common image line or a common row line, as seen by adding any two rank-one matrices with independent images and row covectors. Put a rank-two member in the form diag(1,1,0). Write the matrices of H in blocks, with h ranging over a two-space:

    [ sI₂ + A(h)    b(h) ]
    [    c(h)ᵀ      d(h) ].

The coefficient of s² in the determinant gives d=0. The next coefficient gives c(h)ᵀb(h)=0. Neither map b nor c vanishes identically by the support assumptions. If either has rank one then both do: writing b(h)=ℓ(h)b₀ forces c(h)ᵀb₀=0 identically, and the same reasoning works in the opposite direction. In this case write b(h)=ℓ(h)e₁ and c(h)ᵀ=ℓ′(h)e₂ᵀ after a paired change of bases, using their orthogonality. The remaining determinant coefficient gives ℓℓ′ A₂₁=0, so A₂₁=0 identically. The fixed plane spanned by the first and third input coordinates therefore maps into the first output line for all H.

For this last shape, permute bases to put all allowed entries in the first row or first column. Work with C times an arbitrary three-by-m matrix; transposition gives the same shape and handles multiplication on m rows. The outputs in the two bottom rows span 2m dimensions because the two bottom entries of the first column span a plane. Eliminate 2m output terms by subtracting a linear function of those rows from the first output row. Now set the first input row of the arbitrary matrix to zero. The bottom output rows vanish, and the remaining top row computes the product of an arbitrary row of length two with a two-by-m matrix: the two off-first-column coefficients range over both dimensions by full row support. Its rank is 2m by the second-input flattening. Hence this case costs at least 4m.

If both b and c have rank two, choose h so b(h)=h. The map c(h)ᵀ is then a nonzero scalar multiple of the alternating form det(h,·), by c(h)ᵀh=0. Absorb the scalar in the last row. The constant coefficient of the determinant now gives det(h,A(h)h)=0. In coordinates h=(x,y), the two entries of A(h)h are homogeneous quadrics (P,Q) with xQ=yP. Coprimality of x and y gives (P,Q)=ℓ(h)(x,y) for a linear ℓ. Replace s by s+ℓ(h) to arrange A(h)h=0. The bilinear map (h,k)↦A(h)k is alternating and hence equals v det(h,k) for a constant two-vector v. Subtract v times the last row from the top two rows to remove A. A fixed invertible skew two-by-two matrix on the first two output rows now turns the upper-left block sI₂ into a skew block and makes the top-right block minus the transpose of the lower-left block, up to a sign on the last row. Thus H is the space of alternating three-by-three matrices.

For one input column its tensor has coefficients εₖᵤᵥ, the alternating symbol. Its Koszul flattening has entries Σₖ εₖᵢⱼ εₖᵣₛ with row (i,r) and column (j,s). Acting on a three-by-three matrix X, this sends X to tr(X)I−Xᵀ, with twice its inverse given by Y↦tr(Y)I−2Yᵀ. Lean verifies all 81 integer entries of the scaled inverse. With m independent input columns the flattening is block diagonal of rank 9m. A single simple tensor contributes rank at most two, since exterior multiplication by its first vector has rank at most two. Hence this singular case requires at least ⌈9m/2⌉ products. The arguments give the promised rank gap for the entire class of full-support three-spaces. [Integer inverse](SymmetricWitness.lean)

The 4m threshold is attained. Take H spanned by I₃, E₁₁ and E₁₂. It contains the nondiagonalizable E₁₂, and each of its matrices is a linear combination of the four rank-one matrices E₁₁, E₂₂, E₃₃ and E₁₂. Applying the four rank-one pieces on each of m rows attains 4m.

## Occupancy of arbitrary six-dimensional coefficient spaces

Fix a six-dimensional subspace U of any coefficient axis, and form its three-dimensional physical annihilator H under the trace pairing. All coefficients in U disappear on restriction to H. In any formula of length at most 22, **at most ten coefficients belong to U** whenever H has full row and column support and is not equivalent to the diagonal three-space. Otherwise at most eleven terms would remain to compute a restriction of rank at least twelve. If H is equivalent to the alternating three-space, the bound improves to **eight**, since at least fourteen products remain. These capacities allow U of arbitrary position in the nine-dimensional coefficient space. They apply on each axis by cyclicity. A separate uniform bound for every six-dimensional physical restriction implies that any three-dimensional coefficient space contains at most eight terms at length 22. [Six-dimensional restrictions](six-dimensional-restrictions.md)

## Consequences at support nine through eleven

Apply this to the space H of physical tests of a full symmetric witness. It is three-dimensional and contains an invertible member, and its restricted multiplication has a g-term algorithm. If g≤11, the normalized three-space is the whole diagonal space in suitable bases. Undoing normalization gives a rank-one basis xⱼλⱼ of H, where the xⱼ and λⱼ are each independent. Write C(u)=Σⱼ aⱼ(u)xⱼλⱼ. Reciprocity and the independence of the λⱼ imply aⱼ(u)=cⱼ (uxⱼ) with cⱼ≠0.

When g=9, the nine active middle coefficients are a basis, so each paired tensor vᵢ⊗Aᵢ lies in the target output flattening. From the displayed diagonal form, the flattening is the direct sum of the three spaces (xⱼ⊗xⱼ)⊗Y*. A nonzero decomposable pair in its span has vᵢ along exactly one xⱼ and im Aᵢ on the same line: in the x-basis all off-diagonal coordinates vᵢⱼ(Aᵢ)ₖ must vanish for j≠k. Each of the three blocks has dimension three, so it contains exactly three pairs. The rank-one physical test xⱼλⱼ is active on precisely its three corresponding terms. At larger support size the diagonal and nondiagonal possibilities are subject to the restrictions above. An unrestricted 22-term decomposition remains open.

The alternating identity, the rank inequality for the given active matrices and the alternating-space inverse certificate are kernel-checked in Lean 4.19. The geometry and its application of the cited pencil and Jacobian theorems are mathematical arguments in this note.
