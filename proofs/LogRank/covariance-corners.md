# Exact corners from the covariance of signed blocks

A finite Boolean matrix whose signed blocks have small average negative covariance contains an exact rectangle of identical rows. For \(b\) blocks and at most \(t\) patterns per block, the rectangle retains at least \(1/(2t)\) of the rows and \(1/(2b)\) of the columns. The sufficient covariance threshold involves the real rank \(r\). A separate example shows that a matrix can have two minimum-size signed rectangle decompositions with radically different orientation scores.

## From a variance deficit to an exact rectangle

On the current \(N\)-row matrix, write
\[
 M(x,y)=c(y)+\sum_{i=1}^b H_i(p_i(x),y),
 \qquad p_i:X\longrightarrow T_i,\quad |T_i|\le t ,
\]
where \(c,H_i\) are integer valued. The row patterns are public, and a player can determine \(p_i(x)\) locally after learning \(i\). For a fixed column \(y\), take variances over the uniform row \(x\) and define
\[
 d_y=\sum_i\operatorname{Var}_x\!\left(H_i(p_i(x),y)\right)
           -\operatorname{Var}_x M(x,y).
\]
Thus \(d_y\) is minus the sum of all ordered off-diagonal covariances. The theorem applies to finite sets with duplicate row and column profiles. Uniformity refers to the given input labels.

**An unconditional identity and inequality.** For every such integral presentation of every Boolean matrix, \(d_y\ge0\). Let \(B_y\) count the ordered row pairs that differ in at least two block contributions in column \(y\). Then
\[
 B_y\le 2N^2d_y.
\]
To see the signs, draw two rows \(x,z\) and set \(\Delta_i=H_i(p_i(x),y)-H_i(p_i(z),y)\). The Boolean output difference is \(0\), \(1\), or \(-1\). Hence the integer \(\sum_i\Delta_i^2-(M(x,y)-M(z,y))^2\) is nonnegative and is positive whenever the pair differs in multiple blocks. Its sum over all ordered pairs is \(2N^2d_y\). Equality \(d_y=0\) forces all nonconstant variation in that column to come from one common block. If this holds in every column, Bob sends the block, Alice sends her pattern and Bob sends the answer. The exact cost is at most \(\lceil\log_2 b\rceil+\lceil\log_2 t\rceil+1\) bits for nonempty alphabets and block sets. [IntegerCovarianceRigid.lean](IntegerCovarianceRigid.lean), [CovarianceBlockProtocol.lean](CovarianceBlockProtocol.lean)

**Recovering a block with errors.** For arbitrary \(B_y\), one block and an anchor row suffice to describe that column outside an exceptional set of at most
\[
 \left\lfloor B_y/N\right\rfloor+\left\lfloor\sqrt{B_y}\right\rfloor
\]
rows. Choose an anchor of minimum bad-pair degree. Among rows that disagree with it in precisely one coordinate, keep the largest group having the same differing coordinate. Every pair from two different groups disagrees in at least two coordinates. If \(u\) good, changing rows lie outside the largest group, there are at least \(u^2\) bad ordered pairs. On the retained rows every other block agrees with the anchor. [VarianceBlockApprox.lean](VarianceBlockApprox.lean)

The square-root term is necessary for this statement about a supplied block representation. Take two groups of $u$ rows, changing different blocks, together with any number of baseline rows. The output remains Boolean. Exactly $2u^2$ ordered pairs disagree in two blocks, and every choice of an anchor and a retained block requires at least $u$ exceptional rows. Adding baseline copies makes the floor-division term zero. [VarianceBlockSharpness.lean](VarianceBlockSharpness.lean)

**Removing the errors using rank.** Suppose each column can be predicted from its own choice of block, with at most \(e\) erroneous rows in that column. Select a block chosen by at least \(1/b\) of the columns. Fix one of its patterns on at least \(N/t\) rows. Each selected column is constant outside its own errors on these rows. Choose a basis among the selected columns, of size at most \(r\), and delete at most \(re\) exceptional rows in total. The basis columns are now constant on the surviving rows, so every selected column is constant on them. If \(2tre\le N\), this leaves at least \(N/(2t)\) rows and \(1/b\) of the columns. The retained rows have identical profiles. Keeping the larger output color in the columns gives a monochromatic rectangle at an additional factor of two. The basis-cleaning theorem works over any field. This step uses the same rank argument that appears in Lovett’s purification of almost-monochromatic rectangles, here applied to column-dependent local predictions. [Lovett’s survey, Claim 4.1](https://cseweb.ucsd.edu/~slovett/files/log-rank-advances.pdf), [ApproximateBlockCorners.lean](ApproximateBlockCorners.lean), [CovarianceCorners.lean](CovarianceCorners.lean)

**An average over columns suffices.** For an integer \(B\ge0\), put \(e(B)=\lfloor B/N\rfloor+\lfloor\sqrt B\rfloor\). It suffices that
\[
 4N^2\,\mathbb E_y d_y\le B,\qquad 2tr\,e(B)\le N .
\]
At least half the columns then satisfy \(2N^2d_y\le B\), and the preceding construction applies to this submatrix. The final rank-at-most-one rectangle occupies at least \(1/(4bt)\) of the input pairs. A convenient sufficient choice is \(B\le\lfloor N/(4tr)\rfloor^2\) for \(t,r>0\). These formulas retain their finite-size integer thresholds. [CovarianceAverage.lean](CovarianceAverage.lean), [CovarianceCorners.lean](CovarianceCorners.lean)

If each rank-greater-than-one restriction has such an integral representation, let \(a=\lceil\log_2(4bt)\rceil\) and \(d=\lceil\log_2(r+1)\rceil\) for the original real rank. The resulting exact deterministic protocol costs at most
\[
 8(a+d+1)(d+1)+2
\]
bits. Each restriction may use fresh row patterns, block coefficients, column offsets and covariance budget. This proves polylogarithmic communication when \(b,t\) are quasipolynomial in the rank. The unresolved structural step is to find those representations from rank alone. [HereditaryCovariance.lean](HereditaryCovariance.lean), [CovarianceDescent.lean](CovarianceDescent.lean)

## A minimum-size signed presentation can have linear orientation cost

Let the rows be all subsets \(x\subseteq[n]\) and \(n\) markers \(i\), and the columns all subsets \(y\subseteq[n]\) and \(n\) probes \(j\). The four blocks are as follows.

| Row | Subset column \(y\) | Probe column \(j\) |
|---|---|---|
| Subset \(x\) | \(0\) | \(\mathbf 1[j\in x]\) |
| Marker \(i\) | \(\mathbf 1[i\in y]\) | \(\mathbf 1[i=j]\) |

The rank is \(2n\) in every field. One optimal presentation has \(n\) positive and \(n\) negative terms. On the subset-by-subset rectangle each term has row and column frequencies exactly \(1/2\), so the [orientation score](signed-pivot-protocols.md) there is exactly \(n/2\). The score on the full matrix is at least \(n/8\). These estimates hold for every assignment of term signs to these fixed supports, hence also after reversing the output color and adjoining its constant term. The same matrix has an equally short positive presentation of score at most one on **every** restriction. Consequently, choosing an arbitrary minimum-length factorization cannot establish hereditary small orientation cost. An existence proof can still choose a different presentation on each restriction. [SignedPivotOptimalBarrier.lean](SignedPivotOptimalBarrier.lean), [CancellationBarrier.lean](CancellationBarrier.lean)

The signed presentation with large orientation score also illustrates the block construction. Pair each positive term with the negative term carrying the same index. There are three row patterns per block. On probe columns there are no bad pairs. On subset column $y$, exactly $|y|(|y|-1)$ ordered pairs are bad, joining distinct active marker rows. Discarding those $|y|$ marker rows predicts that column exactly. For every $n\ge11$, the inequality $12n^2\le 2^n+n$ holds and basis cleaning gives a rectangle retaining at least $1/6$ of all rows and $1/n$ of all columns. This uses the original optimal signed terms with a different grouping. [OptimalBlockCorner.lean](OptimalBlockCorner.lean)
