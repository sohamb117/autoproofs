# A joint bound on row and column products

Let \(S\) be a nonempty sign matrix with ordinary real rank \(r\), and let \(R_d(S)\) be the rank of its ordered \(d\)-fold row products. For every \(d\ge1\),
\[
 R_d(S)+R_d(S^\top)\le\binom{r+d-2}{d}+r+1.
\]
Thus row and column products share a dimensional constraint. For degree two it reads \(R_2(S)+R_2(S^\top)\le1+r+\binom r2\). If both quadratic ranks exceed \(Kr\), then \(r\ge4K\). [Joint bound](ProjectiveMomentTradeoff.lean) · [Quadratic consequence](QuadraticGrowthTradeoff.lean)

## Why one dimension can be removed

Choose any row \(x_0\) and column \(y_0\), and multiply the signs in rows and columns to form
\[
 E_{xy}=S_{xy}S_{x_0y}S_{xy_0}S_{x_0y_0}.
\]
The chosen row and column of \(E\) are identically one. These sign changes preserve every raw product rank. The Boolean matrix \(B=(1-E)/2\) vanishes on the two anchors and has ordinary rank \(r-1\). For every \(d>0\), \(R_d(S)=R_d(B)+1\), and the corresponding identity holds after transposition. On Boolean inputs repeated indices allow exactly \(d\) row factors to represent every nonempty square-free monomial of degree at most \(d\). All these functions vanish at the empty anchor profile, so adjoining the constant function adds exactly one dimension. [Anchor rank split](AnchoredSignTable.lean) · [Boolean product space](BooleanRawDegree.lean)

For an arbitrary real matrix \(A\) of rank \(k\), there is also the bound
\[
 R_d(A)+R_d(A^\top)\le\binom{k+d-1}{d}+\operatorname{rank}(A^{\circ d}),
\]
where \(A^{\circ d}\) takes the \(d\)-th power of each entry. A rank factorization of \(A\) gives factorizations through the degree-\(d\) symmetric monomial coordinates. The multinomial expansion pairs the two feature matrices to give \(A^{\circ d}\). The rank inequality for their product bounds the sum of their ranks. For the anchored Boolean matrix and \(d>0\), \(B^{\circ d}=B\). Substituting \(k=r-1\) and adding back both constants yields the stated bound. [Multinomial coordinates](SymmetricMomentFeatures.lean) · [Real-matrix rank bound](SymmetricMomentBound.lean)

## Restriction on hard submatrices

The [adaptive protocol](adaptive-product-ranks.md) shows that if its global communication budget is exceeded, a rectangular restriction remains harder than the chosen terminal cost on which \(R_{j+1}>K R_j\) in each orientation for every \(1\le j\le L\). On that same restriction, write \(r_*\) for the ordinary rank of its sign table. When \(L\ge1\), its rank necessarily satisfies both
\[
 4K\le r_*,\qquad 2(K^L r_*+1)\le\binom{r_*-1+L}{L+1}+r_*+1.
\]
The second inequality follows by multiplying the strict growth estimates up to degree \(L+1\), then applying the joint dimension bound. These conditions still permit large values of \(r_*\). They give necessary numerical tests for a hard restriction; controlling its communication in the surviving cases is open. [Hard-submatrix theorem](MomentGrowthCore.lean)
