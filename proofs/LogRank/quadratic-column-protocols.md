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
