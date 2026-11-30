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

The geometric pencil classification is proved above. The finite-dimensional substitution and triangular rank calculation for the two-row Jordan lower bound are formalized in Lean 4.19. [Lean proof](ThreeDimensionalQuotient.lean)
