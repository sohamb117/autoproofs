# Multiplication restricted to three-dimensional spaces of 3×2 matrices

Let H be a three-dimensional complex vector space of 3×2 matrices. For every positive m, the bilinear rank of (X,Y)↦XY, for X∈H and Y∈M₂,ₘ, equals **3m if H has a basis of rank-one matrices, and 4m otherwise**. At m=3 this rules out ranks 10 and 11 for these complex restrictions. When a rational multiplication formula is extended to the complex numbers, the same classification gives lower bounds for its restrictions.

## A two-row Jordan block costs 3m

Consider (a,b;u,v)↦(a u+b v,b u), where u,v are independent rows of length m. Set u=0 and vary v with b=1. The second-factor linear forms restricted to v must span its m-dimensional dual since the top output recovers v. Choose m of those restrictions as a basis and solve their full second-factor forms to zero by substituting v=L u for one linear map L. The resulting output is (a u+b L u,b u). As a,b,u vary, the linear span of its values is the entire 2m-dimensional output space. At (a,b)=(1,0) it contains (u,0), and at (0,1) it contains (L u,u). At least 2m other terms are therefore necessary. The separate products a u,b v,b u give the matching upper bound.

## The pencil in three variables

Identify H with a parameter space of columns h∈ℂ³. The two columns of the corresponding matrix are M₀h and M₁h for a 3×3 pencil. There is no common right kernel. If the joint image of M₀,M₁ is a plane, H is a hyperplane in M₂,₂. It is spanned by rank-one matrices. A rank-one normal reduces to the triangular pattern with three available entries. A rank-two normal gives the rank-one conic spanning the trace-zero matrices. The lower bound 3m for both hyperplanes was proved in the rectangular restriction argument. A rank-one basis supplies a 3m-term formula by evaluating each scalar coefficient of X on m columns. Joint image dimension one is impossible. [Hyperplane argument](hyperplane-cuts.md)

Henceforth suppose the joint image is three-dimensional. The output flattening has rank 3m, since each column of Y can be used separately and the images of H span the three-space. If the pencil has an invertible member, change the column basis and coordinates to obtain H={[h,Mh]}. Its rank-one matrices correspond exactly to eigenvectors of M, so H has a rank-one basis precisely when M is diagonalizable. This case again has rank 3m.

If M is not diagonalizable, take a two-dimensional invariant plane on which M is a single Jordan block. Use a basis whose first two vectors span the plane. The third output row is c(u+λv), where c is the third coordinate of h, λ is the action on the quotient, and u,v are the two rows of Y. Choose m output factors independent on this third row. Subtract a suitable linear function of it from the other output rows to eliminate these m terms. Setting c=0 preserves the remaining two rows and gives multiplication for the invariant Jordan plane. A change of the input rows and of coordinates on that plane puts it in the two-row form above. Its lower bound 3m gives a total of at least 4m.

For the upper bound it suffices to use four terms on one column and repeat on m columns. For a Jordan block of size two and a scalar block, the two-row formula above uses three products and the scalar block uses one. For a Jordan block of size three, subtract its eigenvalue by changing the two input coordinates. The required outputs are (a u+b v,b u+c v,c u). They are three coefficients of the polynomial (c+b t+a t²)(u+v t), which is recovered by four scalar evaluations and interpolation.

## Singular pencils

Suppose every member of the pencil is singular. Some member has rank two. Otherwise the span of two nonzero rank-one matrices all of whose combinations have rank at most one has a common image or a common row direction. In three dimensions this contradicts full image support or the absence of a common right kernel.

Put one rank-two member into the form diag(1,1,0), and write the other in blocks as ((A,b),(cᵀ,d)). The coefficients of the identically zero determinant of their pencil give d=0, cᵀb=0, and cᵀadj(A)b=0. Both b,c are nonzero by the joint kernel and image conditions. In coordinates on the first two rows and columns preserving the chosen rank-two member, take b proportional to the first coordinate vector and cᵀ proportional to the second coordinate row. Scaling the third row and column normalizes those two coefficients to one. The last determinant condition forces A₂₁=0. If h=(h₁,h₂,h₃), the two image columns now have the form

    (h₁,h₂,0)ᵀ  and  (A₁₁h₁+A₁₂h₂+h₃,A₂₂h₂,h₂)ᵀ.

Changing the third parameter and subtracting A₂₂ times the third output row from the second reduces H to the matrices with rows (a,b),(c,0),(0,c). Their rank-one part is exactly the plane c=0 and cannot span H. The output on m columns is (a u+b v,c u,c v). The bottom two rows have joint output span 2m and vanish at c=0. Eliminating 2m output terms there and setting c=0 leaves the top row a u+b v, which has rank 2m by its second-input flattening. The four separate products attain 4m.

## Consequences for square multiplication

Suppose an image plane contains ten first factors of a rank-at-most-22 square formula, or nine of a rank-at-most-21 formula. For that plane the external substitution and internal quotient bounds force e=3, where E spans the restrictions of all outside last factors to the plane. Its annihilator H is three-dimensional. The ten or nine inside terms compute its restriction, so its complex rank is at most ten. The dichotomy proves that H has a complex rank-one basis and the restriction has exact complex rank nine. This holds cyclically and for the transpose-dual versions. [Plane occupancy](occupancy.md)

### A nine-term plane at length 21

Suppose the induced three-dimensional H has full output support. Take a rank-one basis zⱼuⱼᵀ of H. Its three columns zⱼ are independent by full support. In coordinates dual to this basis let eⱼ denote the coefficient evaluating the j-th basis coordinate. With the transpose convention for the plane quotient, the lines of uⱼ lie in the given image plane U. Flatten the restricted tensor on its nine-dimensional middle factor. The span of the opposite paired endpoint factors for the target is

    W = Y* ⊗ span{u₁⊗e₁, u₂⊗e₂, u₃⊗e₃}.

Here dim Y=3. In a nine-term formula the nine middle factors are a basis, so every pair Aₜ⊗dₜ is individually in W, where dₜ is its restricted last factor. If the j-th coordinate of dₜ is nonzero, this inclusion forces im Aₜ⊂⟨uⱼ⟩. In particular every Aₜ has rank one. Group the indices j by the line of uⱼ. A group of k indices corresponds to a 3k-dimensional block of W, and only terms whose image is that line contribute to it. At least 3k such terms are needed. The length-21 line cap is four. All three lines must therefore be distinct, with exactly three of the nine first-factor images on each.

### A ten-term plane at length 22

In the full-support case of a ten-term plane, the ten middle factors still span all nine dimensions. Project each Aₜ⊗dₜ modulo W. The target is zero after projection; the ten projected pairs therefore span dimension at most one, by rank-nullity applied to the middle-factor coefficient matrix. Choose a nonzero functional ℓⱼ on U annihilating uⱼ. Coordinates on the quotient identify its individual vectors with 3×3 matrices whose j-th row is dₜⱼ ℓⱼAₜ, a covector on Y. All ten matrices are multiples of one matrix M, taken as zero if they all vanish.

Assume the three uⱼ lines are distinct. If row j of M vanishes then dₜⱼ≠0 forces im Aₜ⊂⟨uⱼ⟩. The j-th target block uses three independent covectors on Y, giving at least three such images on this line. If M has no zero row, the ten full pairs span more than nine dimensions because they span W and at least one pair is outside W. Thus all ten are independent and every dₜ is nonzero. All terms with nonzero image modulo W have dₜⱼ≠0 for each j. If M has rank at least two, the images under the three ℓⱼ show that each such Aₜ has rank two. Any two rows of M are then independent, because any two ℓⱼ are independent. Write ℓ₃=αℓ₁+βℓ₂, with both coefficients nonzero. The unique linear relation on the three fixed rows of M determines all ratios dₜ₁:dₜ₂:dₜ₃. It also determines the projective Aₜ from its first two ℓ rows. Thus all nonzero projected pairs come from proportional *full* pairs Aₜ⊗dₜ. There must be at least two of them since their contributions cancel against nonzero middle factors. In that case all ten pairs span at most nine dimensions. Their span contains the nine-dimensional W and therefore equals W, a contradiction. Hence M has rank one. Each term with nonzero image modulo W then has rank-one Aₜ with the same row line in Y*. The other terms already have rank-one Aₜ on one of the three uⱼ lines. Projecting Y* modulo the common row line leaves a two-dimensional block for each j, so at least two of the other first factors lie on each of the three uⱼ lines. These conclusions give an explicit necessary condition on every ten-term plane under the stated full-support and distinct-line hypotheses.

The geometric pencil classification is proved above. The finite-dimensional substitution and triangular rank calculation for the two-row Jordan lower bound are formalized in Lean 4.19. [Lean proof](ThreeDimensionalQuotient.lean)
