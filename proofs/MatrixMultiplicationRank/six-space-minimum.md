# The minimum rank of a six-dimensional 3×3 restriction on three rows is fifteen

For every complex six-dimensional subspace H⊂M₃, the map (C,T)↦TC with C∈H and T an arbitrary 3×3 matrix has ordinary tensor rank at least **15**. The full three-by-two rectangle, embedded by a zero column, has rank fifteen and attains the minimum. In particular, in any exact rational or complex length-22 formula at most **seven coefficient matrices on one axis** can belong to any one three-dimensional linear space. Restricting to its annihilator removes those terms. The rank lower bound holds uniformly over all positions of the three-space. [Rank of the rectangle](hyperplane-cuts.md)

We use the notation R(H,m) for m independent rows of T. The previously proved lower bound 2R(H,m)≥9m reduces the possible fourteen-product equality at m=3 to a symmetric space or to a space admitting a four-dimensional block, with a specific output-column cut in the block case. The proof below excludes both. [Equality reduction](six-dimensional-restrictions.md)

## A five-dimensional symmetric restriction costs 5m

Let Eᵢⱼ denote the matrix units, and take these five symmetric slices:

    E₁₁+E₃₃,  E₁₂+E₂₁,  E₁₃+E₃₁,  E₂₂+E₃₃,  E₂₃+E₃₂.

For five first parameters, the second Koszul flattening on one free column has size 30×30. It wedges a two-vector in a five-space with the parameter vector, and its matrix entries for a triple a<b<c are the slice blocks Sₐ, −Sᵦ and S𝚌 on the pairs (b,c), (a,c) and (a,b). Each simple tensor gives rank at most C(4,2)=6. The file below checks an integer matrix whose product with this flattening is twice the identity. Thus m copies have rank 30m and force R(H,m)≥5m whenever H contains this five-space. This also proves R(H,m)≥5m for every six-dimensional H whose annihilator contains no rank-one matrix: a strict smaller value would give R(H_w,m)<4m for every w, so the earlier classification would force H to be equivalent to the symmetric space. In particular a six-dimensional symmetric space costs at least fifteen on three rows. [Integer and polynomial certificates](SixSpaceMinimum.lean)

## Four-dimensional blocks

Suppose now that R(H,3)≤14 and the annihilator contains a rank-one matrix wμ. The earlier reduction shows that H_w={C:Cw=0} must be the entire space of maps V/⟨w⟩→P for a plane P⊂W. The case Hw=0 is a full rectangle of rank fifteen and has already been excluded. The two remaining parameters of H identify with the plane E=Hw by evaluation at w. In chosen complements U of ⟨w⟩ and of P in W, the matrices of H are

    [ a(t)   B    ]
    [ b(t)   c(t) ],

where the first column (a(t),b(t)) ranges over E, B:U→P is unrestricted, and c(t) is a linear functional on U for each t. Here B absorbs the upper block of any chosen linear section of evaluation at w.

If E≠P, all bottom rows of these matrices range over a space of dimension at most two. They annihilate some nonzero w′. Since some b(t)≠0, w′ is independent of w. Write w′=sw+q with q∈U nonzero. Every t occurs among the matrices killing w′: the bottom equation already holds, and Bq can take any prescribed value in P. Variations of B with Bq=0 have images spanning P, while Cw ranges over all of E. Consequently H_{w′} has full three-dimensional image support. Its dimension is at least four since Hw′ lies in P. Four of its dimensions can be selected with full image support. They cost twelve on three rows by the rectangular restriction theorem. Eliminating three output coordinates at w′ before this restriction gives at least fifteen. The elimination applies since Bq ranges over P. [Four-dimensional rectangular restriction](hyperplane-cuts.md)

It remains to take E=P, with b=0 and a(t)=t. If c vanishes, H is again a full rectangle. If c has rank one as a map P→U*, the bottom rows kill some nonzero q∈U. The same elimination at w′=q works. Every t is allowed, the B with Bq=0 have images spanning P, and some c(t)≠0 supplies an image outside P. If c is an isomorphism, choose bases of U and P making c(t)=tᵀ. Reordering columns gives the sole remaining family

    H₀ = { [ B    t ] : B∈M₂, t∈ℂ² }.
         [ tᵀ   0 ]

## Removing one term from the remaining family

Every formula for this H₀ has a first-parameter form ℓ nonzero on the matrix with t=0 and B=J, where J is the nonzero alternating 2×2 matrix with upper-right entry 1. Otherwise it gives zero on that nonzero slice. Restricting to ker ℓ removes at least one term.

Write ℓ(B,t)=tr(DᵀB)+uᵀt. The condition on J says D is nonsymmetric. Left and right block shears independently add v tᵀ and t wᵀ to B, for constant vectors v,w. They preserve the full family and adjust u by the sum of the images of D and Dᵀ. Those images jointly span the plane: if their sum were a line, D would be a scalar multiple of xxᵀ. We may therefore set u=0.

Simultaneous changes B↦PBPᵀ and t↦Pt permit congruence of D. Scale ℓ to put D=S+J with S symmetric. For nonsingular S choose an isotropic basis with determinant one, putting its diagonal to zero while preserving J. The case S=0 also has this form. Writing s for its off-diagonal entry, the allowed B are spanned by E₁₁, E₂₂ and (1−s)E₁₂+(1+s)E₂₁. The five slices for ker ℓ are these three together with E₁₃+E₃₁ and E₂₃+E₃₂.

For s²≠1 the displayed five slices have second Koszul flattening of rank at least 27 on one column. The certificate selects a 27×27 minor A(s) and a degree-four integer polynomial matrix P(s) satisfying P(s)A(s)=2(s²−1)I. Lean checks every coefficient through degree five in every entry of the product, and the polynomial multiplication identity. Therefore three independent columns give rank at least 81. Each product contributes at most six, so the remaining restriction requires at least fourteen products. [Polynomial certificate](SixSpaceMinimum.lean)

At s=1 the permitted off-diagonal entry of B is B₂₁. Eliminating the second output column on the m-row version costs m terms and then sets the second column of C to zero. The surviving three-by-two matrices, with zero column removed, have columns (a,b,t)ᵀ and (t,0,0)ᵀ. The first vector ranges freely and the second equals a fixed nonzero square-zero matrix times the first. This graph has no rank-one basis because that operator is nondiagonalizable. Its restricted multiplication costs 4m. Thus the original five-space costs at least 5m. The case s=−1 interchanges the first two indices. [Graph classification](three-dimensional-quotients.md)

For rank-one S, a determinant-one basis change makes S=diag(1,0) over ℂ. The allowed B are spanned by E₁₁+E₂₁, E₂₂ and E₁₂+E₂₁, with the same two t-slices. A second 27×27 minor has a certified integer inverse after scaling by two. Thus this five-space also needs at least fourteen products on three rows. Together with the initially removed term, every formula for H₀ has at least fifteen products.

## Smaller coefficient subspaces

For d≥6, any d-dimensional physical matrix space on three rows has rank at least 15+(d−6). Restricting the first parameter to the kernel of a nonzero first form in a decomposition removes at least one term and one dimension; repeat until six dimensions remain. Hence at length 22 a coefficient subspace of dimensions one, two or three contains at most five, six or seven terms, respectively.

## Verification and scope

Lean 4.19 checks the two integer inverse identities, all 4,374 coefficient equalities in the polynomial inverse identity, and the polynomial product rule. The three entrywise certificates print no axioms. The stored-degree check and the polynomial product rule print only propositional extensionality. The reductions using changes of bases, elimination, and the earlier rectangular classification are mathematical arguments above. The seven-term occupancy bound follows by restriction and cyclic symmetry. It currently leaves open coefficient lists in which every eight matrices on each axis span at least four dimensions.
