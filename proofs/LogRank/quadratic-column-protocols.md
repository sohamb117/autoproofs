# Deterministic protocols from quadratic relations among sign columns

Let \(S=1-2M\) for a Boolean communication matrix \(M\). Select \(r=\operatorname{rank}_{\mathbb R} S\) actual sign columns \(C_1,\ldots,C_r\) spanning the column space. Define \(L\) to be the space of real symmetric zero-diagonal matrices \(Z\) for which \(\sum_{j,k}Z_{jk} C_j(x)C_k(x)\) is constant over all input rows \(x\). For each coordinate \(i\), let \(L_i\) be the image of \(L\) under projection to its \(i\)-th row, and put \(h_i=\dim L_i\). Each dimension can be computed by linear algebra on the given matrix.

## Counting distinct columns

For any actual sign column, write \(S_y=\sum_j a_jC_j\). Its square is identically one and every \(C_j^2=1\), so the matrix of off-diagonal products \(a_ja_k\) belongs to \(L\). Whenever \(a_i\ne0\), division of its \(i\)-th row by \(a_i\) shows \(a\in\mathbb Re_i+L_i\). Thus all columns with nonzero \(i\)-th coefficient lie in a subspace of dimension at most \(h_i+1\). [QuadraticCoefficientSpace.lean](QuadraticCoefficientSpace.lean)

With at least one row, every sign column has a nonzero coefficient. A \(q\)-dimensional subspace contains at most \(2^q\) sign vectors, since some \(q\) coordinates determine every vector in it. The number of distinct sign columns is consequently at most \(\sum_i 2^{1+h_i}\). Bob can send the name of his column and Alice can announce the requested bit. The cost is at most \(\lceil\log_2 r\rceil+\max_i h_i+2\) bits when \(r>0\). Empty input domains have a leaf protocol. [QuadraticColumnProtocol.lean](QuadraticColumnProtocol.lean) · [SignSubspaceLookup.lean](SignSubspaceLookup.lean)

## A single coordinate per restriction

The two-way protocol requires only one small \(h_i\) on one side of each hard restriction. On that restriction choose the public basis and coordinate. Bob transmits whether the coefficient of his column at \(i\) is nonzero. On the zero branch the remaining columns lie in a hyperplane and have rank at most \(r-1\). On the nonzero branch their rank is at most \(h_i+1\). When \(h_i\le w\) and \(r>w+1\), both ranks decrease and their sum is at most \(r+w\). A transposed certificate lets Alice speak instead. [QuadraticPivotProtocol.lean](QuadraticPivotProtocol.lean)

Suppose every rectangular restriction of sign rank greater than \(w+1\) admits either a direct \(c\)-bit protocol or a basis with one incident dimension at most \(w\) on either side. For \(1+\operatorname{rank}_{\mathbb R} M\le2^d\), the resulting exact deterministic protocol costs at most
\[
 4\bigl(d+\max\{c,w+3\}\bigr)+1.
\]
The proof charges child ranks against \(\max\{1,r-w\}\) and balances the protocol tree. This permits arbitrarily unbalanced queries and a different basis or speaker in every restriction. For arbitrary Boolean matrices, existence of an inexpensive terminal or a small incident dimension at the required restrictions remains open. [RankOverlapBudget.lean](RankOverlapBudget.lean) · [SignedRankTerminal.lean](SignedRankTerminal.lean)

## An unconditional bound from ranks of pairwise products

For any finite Boolean matrix, let \(r=\operatorname{rank}_{\mathbb R} S\). Form the real matrix \(P_{(x,x'),y}=S_{xy}S_{x'y}\) of all ordered row products, and let \(t=\operatorname{rank}_{\mathbb R}P\). Then
\[
D(M)\le 2\lceil\log_2(r+1)\rceil+\lfloor\sqrt{2(t-r)}\rfloor+2.
\]
The sender names a column and the recipient announces the answer. Interchanging the players lets the protocol use the smaller product rank of \(S\) and \(S^\top\). This estimate applies to every matrix and gives polylogarithmic communication whenever the excess product rank is polylogarithmic in \(r+1\). Empty input domains admit a leaf protocol. [QuadraticDeficitProtocol.lean](QuadraticDeficitProtocol.lean)

Fix a row \(x_0\) and multiply each column by its entry in that row. Encode the resulting normalized column by the set of rows with negative sign. Each such set determines the original column up to its overall sign. On these sets the real span of the constant and the coordinate indicators has dimension exactly \(r\). All quadratic Boolean monomials lie in the span of the rows of \(P\), since the indicator at row \(x\) equals \((1-S_{x_0 y}S_{xy})/2\). Products of two such indicators reduce to linear combinations of four rows of \(P\). [NormalizedSignMoments.lean](NormalizedSignMoments.lean)

Greedy elimination of the square-free Boolean monomials in graded order produces a downward-closed family \(F\). It has one member per distinct normalized column, and its number of members of degree at most \(k\) equals the rank of degree-at-most-\(k\) evaluations. Consequently \(F\) has \(r\) members of size at most one and at most \(t-r\) pairs. Every member of size two or more is a clique in the graph whose edges are those pairs. A graph with \(m\) edges always has a vertex of degree at most \(\lfloor\sqrt{2m}\rfloor\) in each nonempty subgraph. Deleting such vertices gives at most \(1+n+m2^{\lfloor\sqrt{2m}\rfloor}\) members for \(n\) active coordinates. The resulting binary index for \(F\), one column-sign bit, and one output bit give the bound above. [StandardMonomialBasis.lean](StandardMonomialBasis.lean) · [PosetCliqueCount.lean](PosetCliqueCount.lean)

The same estimate holds with \(t-r\) replaced by \(h=1+\binom r2-\operatorname{rank}T\), where \(T\) has a constant column and the unordered pairwise products of actual basis columns of \(S\). Indeed, \(h=\dim L\) is independent of the choice of sign basis. Writing a column in that basis with coefficient vector \(a\), its tensor square consists of a diagonal term in at most \(r\) dimensions and the linear image of its off-diagonal products \(a_i a_j\) in \(L\). Thus \(t\le r+h\). Neither product-rank expression is known to give a polylogarithmic cost for all matrices. [BilinearSignDimension.lean](BilinearSignDimension.lean) · [QuadraticProductDimension.lean](QuadraticProductDimension.lean)

The square-root dependence is already attained in order of magnitude for one-way column naming. In the sign table indexed by a coordinate \(i\in[r]\) and an arbitrary Boolean word \(y\), set \(S_{iy}=(-1)^{y_i}\). For \(r\ge1\) there are exactly \(2^r\) distinct columns, the sign rank is \(r\), and the ordered row-product rank is \(1+\binom r2\). Its excess is therefore \(\binom{r-1}{2}\), and naming an arbitrary column requires \(r\) bits. [CubeMomentSharpness.lean](CubeMomentSharpness.lean)

## Small growth in higher product ranks

For \(d\ge0\), let \(R_d\) be the real rank of the matrix with a row for every ordered tuple \((x_1,\ldots,x_d)\) and entries \(\prod_{i=1}^d S_{x_i y}\). Tuples may repeat a row. For a nonempty row set this rank equals the dimension of the degree-at-most-\(d\) Boolean monomials on the normalized columns. Indeed, the anchor row becomes constant one after normalization, so tuples can be padded to length \(d\). Changing back from normalized signs multiplies each column by its anchor sign to power \(d\), an invertible scaling. [HigherSignMoments.lean](HigherSignMoments.lean)

For any integers \(B>0\) and \(k\ge0\), the condition
\[
 R_{k+1}-R_k<\binom B{k+1}
\]
implies an exact deterministic protocol of cost at most \((B-1)\lceil\log_2 r\rceil+2\) bits for \(r\ge1\). In the downward-closed monomial basis, the left side counts the members of size \(k+1\). Any member of size at least \(B\) would contain at least \(\binom B{k+1}\) of them. Thus every member has size at most \(B-1\). The empty set and the active singleton coordinates together have cardinality at most \(r\), so at most \(r^{B-1}\) members are possible. [HigherMomentCount.lean](HigherMomentCount.lean) · [HigherMomentProtocol.lean](HigherMomentProtocol.lean)

At a plateau \(R_{d+1}=R_d=q\), the number of normalized column directions equals \(q\) exactly, for every choice of anchor. The monomial basis then has no member of size \(d+1\). Downward closure rules out every larger size, so its entire cardinality is its degree-\(d\) count. At most \(2q\) original sign columns occur and a protocol costs at most \(\lceil\log_2 q\rceil+2\) bits. [MomentPlateau.lean](MomentPlateau.lean) · [HigherMomentProtocol.lean](HigherMomentProtocol.lean)

Taking \(B=3\) and \(k=2\), equality \(R_3=R_2\) gives a protocol of cost \(2\lceil\log_2 r\rceil+2\). This can apply at the largest possible quadratic increment for a normalized profile with \(n\) active coordinates. Take columns to be the subsets of \([n]\) of size at most two. Each of the \(n\) ordinary rows records whether its index is in the set, and an anchor row is identically zero. This Boolean matrix has sign rank \(1+n\) and \(R_2=R_3=1+n+\binom n2\). [CubicSaturationExample.lean](CubicSaturationExample.lean) · [HigherMomentProtocol.lean](HigherMomentProtocol.lean)

## Large excess on both sides of an easy interactive problem

Alice holds an index \(i\) and an \(n\)-bit word \(a\), while Bob holds a word \(b\) and an index \(j\). The requested bit is \(b_i\mathbin{\mathrm{XOR}}a_j\). The sign matrix has rank \(r=n^2\). Both its row-product and column-product ranks equal \(n(1+\binom n2)\), giving excess \(n\binom{n-1}{2}\) on both sides. For \(n\ge6\), each excess is at least \(n^3/4\). These identities follow by factoring the sign matrix and its ordered products as tensor products of coordinate lookup tables. [CrossedCubeMoments.lean](CrossedCubeMoments.lean)

The players can compute the bit in \(2\lceil\log_2 n\rceil+2\) bits. Alice sends \(i\), Bob sends \(j\) and \(b_i\), and Alice announces the answer. Thus bounding the quadratic excess of one of the two orientations by a polylogarithm at the root fails even for logarithmic-cost problems. [CrossedCubeProtocol.lean](CrossedCubeProtocol.lean)
