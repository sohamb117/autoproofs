# Rank-decreasing rectangles from bordered minors

Let \(M\) be a finite, nonempty rectangular matrix over a field \(K\), of rank \(r\). Choose any nonempty family of invertible \(t\times t\) submatrices, specified by ordered lists of rows and columns. Select one member uniformly, append an independently uniform row and column of \(M\), and let \(\eta\) be the probability that the resulting \((t+1)\times(t+1)\) matrix is invertible. Appended coordinates may repeat a selected coordinate.

**If \(\eta\le 1/8\), there is a submatrix of rank at most \(t\) retaining at least half the columns and at least \(2^{-1-\lceil16\eta(r-t)\rceil}\) of the rows.** The choice of pivot family contributes no communication overhead. The argument counts determinants of the original matrix and applies over every field. [MinorFrequencyDescent.lean](MinorFrequencyDescent.lean)

## Proof

For pivot rows \(I\), pivot columns \(J\), and \(P=M[I,J]\), put
\[
 B=M[:,J]P^{-1}M[I,:],\qquad W=M-B.
\]
The block determinant formula gives
\[
 \det M[I\mathbin{+\!\!+}x,J\mathbin{+\!\!+}y]=\det(P)\,W(x,y).
\]
Here \(+\!\!+\) denotes appending one coordinate. Some pivot has extension frequency at most the family average, so \(W\) has support density at most \(\eta\). Appending copies of the pivot rows and columns to the whole matrix preserves its rank. Block elimination on that matrix gives \(\operatorname{rank}(W)=r-t\). Apply the sparse zero-rectangle theorem to \(W\). On the resulting rectangle \(M=B\), and \(B\) factors through \(K^t\). [BorderedMinorFrequency.lean](BorderedMinorFrequency.lean), [SchurWindowRank.lean](SchurWindowRank.lean), [sparse-pivot-corners.md](sparse-pivot-corners.md)

For independent ordered samples with replacement, let \(p_j\) denote the probability that the sampled \(j\times j\) submatrix is nonsingular. Conditioning on all invertible \(t\)-pivots gives \(\eta\le p_{t+1}/p_t\) when \(p_t>0\). An invertible border can have a singular leading minor, which explains the direction of the inequality. [BorderedMinorFrequency.lean](BorderedMinorFrequency.lean)

## Hamming approximation and communication

More generally, let a matrix \(B\) over \(K\) agree with \(M\) on all but an \(\varepsilon\le1/8\) fraction of its entries. There is a rectangle on which the two matrices agree everywhere, retaining half the columns and at least \(2^{-1-\lceil16\varepsilon u\rceil}\) of the rows, for \(u=\operatorname{rank}_K(M-B)\). The elementary bound \(u\le\operatorname{rank}_K M+\operatorname{rank}_K B\) gives a version in terms of rank and ordinary entrywise Hamming distance alone. A bordered-minor certificate supplies the approximation above and attains \(u=r-t\). [HammingRigidityCorners.lean](HammingRigidityCorners.lean), [HammingRigidityProtocol.lean](HammingRigidityProtocol.lean)

For a Boolean matrix fix a field \(K\) and integers \(k,d\) with \(2^d\ge 1+\operatorname{rank}_{\mathbb R}M\). Suppose each restriction \(A\) of \(K\)-rank greater than one admits either a direct deterministic protocol costing at most \(k+2\) bits, or an approximation \(B\) with
\[
  2\operatorname{rank}_K B\le\operatorname{rank}_K A,\qquad
  \varepsilon\le1/8,\qquad
  16\varepsilon\,\operatorname{rank}_K(A-B)\le k.
\]
The verified protocol costs at most \(8(k+d+3)(d+1)+2\) bits. Thus a polylogarithmic \(k\) suffices. The approximation need not be Boolean. [HammingRigidityProtocol.lean](HammingRigidityProtocol.lean)

## Where the minor criterion fails

For the index matrix \(M(x,i)=x_i\), with \(x\in\{0,1\}^n\) and \(i\in[n]\), the rank is \(n\) over every field. Every invertible \(t\)-pivot has extension frequency at least \((n-t)/(2n)\). At a column outside the pivot, pair rows by flipping that coordinate. The pivot-based prediction is the same for both rows, while their true entries differ. At least one bordered determinant in each pair is nonzero. Consequently \(t\le n/2\) implies \(\eta\ge 1/4\) for every nonempty pivot family, including families chosen after seeing the whole matrix. The direct protocol sends the column index and the selected bit in \(\lceil\log_2 n\rceil+1\) bits. [MinorFrequencyIndex.lean](MinorFrequencyIndex.lean), [RankWidthIncidence.lean](RankWidthIncidence.lean)

The open structural step is to guarantee a cheap protocol or a dense rank-decreasing corner for every hard restriction of an arbitrary Boolean matrix. The index calculation isolates a failure of the minor-frequency condition. It permits both the more general Hamming approximation criterion and the possibility of inverse-quasipolynomial corners in unrestricted matrices.
