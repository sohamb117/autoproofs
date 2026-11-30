# Sparse support, half-column zero rectangles, and signed covers

Let \(M\) be a finite matrix of rank at most \(r\), over any field, with a fraction \(\varepsilon\le 1/8\) of entries nonzero. **There is an all-zero rectangle containing at least half the columns and at least \(\tfrac12(1-4\varepsilon)^r\) of the rows.** A Boolean incidence matrix gives a matching \(2^{-\Theta(\varepsilon r)}\) dependence on the row fraction when half the columns must be kept.

This construction also gives a sufficient condition for log-rank descent. A proposed disjoint rectangle cover may fail arbitrarily badly on its exceptional inputs. If a matrix of rank \(u\) over any field flags all the failures and has support density \(\varepsilon\), then the communication overhead for selecting an error-free corner is \(O(1+\varepsilon u)\) in its logarithmic density.

## Why sparse support gives an exact corner

Write \(\varepsilon\le a/d\), with positive integer \(d\). Keep the half of the rows guaranteed to contain at most \(2an/d\) nonzeros, where \(n\) is the number of columns. Until at least half the columns vanish on the current rows, some live column is nonzero on at most a \(4a/d\) fraction of them. This follows by counting nonzeros across the live columns. Keep the rows where this column vanishes. The row span shrinks strictly, since it now lies in a coordinate hyperplane that omitted a previous row. Repeating at most \(r\) times yields the exact finite bound
\[
  (d-4a)^r\,|X|\ \le\ 2d^r\,|L|,
  \qquad |Y|\ \le\ 2|Q|,\qquad M[L,Q]=0
\]
when \(4a\le d\). Under \(8a\le d\) and \(16ar\le kd\), it follows that \(|X|\le 2^{k+1}|L|\). The choices only inspect the support and the field rank. [SparsePivotDescent.lean](SparsePivotDescent.lean), [SparsePivotExponent.lean](SparsePivotExponent.lean)

For sharpness, let the rows of \(M\) be all \(j\)-subsets of \([2m]\), the columns the elements of \([2m]\), and \(M(A,i)=\mathbf1[i\in A]\). Its density is \(j/(2m)\) and its real rank is \(2m\) for \(0<j<2m\). For any set \(Q\) of columns the exact number of rows vanishing on \(Q\) is \(\binom{2m-|Q|}{j}\). Thus \(|Q|\ge m\) forces
\[
  \frac{|L|}{|X|}\le \frac{\binom m j}{\binom{2m}j}\le 2^{-j}=2^{-\varepsilon r}.
\]
This covers arbitrarily small positive densities and arbitrarily large \(\varepsilon r\). When both sides may shrink together, Lovett’s sparse real-matrix conjecture seeks \(2^{-O(\sqrt{\varepsilon r})}\) on each side. Hunter, Milojević, Sudakov and Tomon proved a square-root bound for nonnegative integer matrices using their **mean entry**. [HalfColumnSharpness.lean](HalfColumnSharpness.lean), [Lovett’s sparse-matrix question](https://publications.mfo.de/bitstream/handle/mfo/4383/OWR_2025_42.pdf#page=67), [Hunter et al.](https://arxiv.org/abs/2411.13510)

## A signed presentation only needs an error-free corner

Suppose a family of \(s\) positive rectangles counts one output color of a Boolean matrix correctly wherever an auxiliary matrix \(W\) is zero. The color may be flipped as a function of the column. A count equal to a Boolean bit is automatically a disjoint cover on those inputs. Let \(u\) be the field rank of \(W\), let its support density be at most \(a/d\le1/8\), and choose integers \(h,k\) with \(s+1\le2^h\) and \(16au\le kd\). A zero rectangle of \(W\) retains at least \(2^{-k-1}\) of the rows and half the columns. Running the disjoint-cover protocol there and taking a largest transcript rectangle gives a monochromatic rectangle of relative area at least
\[
  2^{-E},\qquad E=h(2h+1)+k+3.
\]
If every restriction of real rank greater than one has such a certificate, with the same budgets \(h,k\), the verified exact deterministic cost is \(8(E+\ell+1)(\ell+1)+2\), where \(r+1\le2^\ell\). The witness may have arbitrary entry values and may flag extra inputs. [SparseErrorProtocol.lean](SparseErrorProtocol.lean)

For a signed rectangle decomposition \(M=P-N\), take the original positive rectangles for \(P\) and the negative-count matrix \(N\) for \(W\). Here \(\varepsilon\) is the fraction of inputs on which **any** negative rectangle is active. Its multiplicity there is unrestricted. Alternatively, any low-rank witness whose zeros certify that \(N=0\) suffices. The arbitrary-matrix existence question is whether a restriction admits a short presentation with \(\varepsilon u\) polylogarithmic in real rank, or a comparably cheap corner from another construction. [SignedNegativeCorners.lean](SignedNegativeCorners.lean)

## Common anchors improve the covariance criterion

For an integral representation \(M(x,y)=c(y)+\sum_i H_i(p_i(x),y)\), set \(s=\sum_i|T_i|\), where \(p_i(x)\in T_i\). Write
\[
 \delta_y=\sum_i\mathrm{Var}_x\bigl(H_i(p_i(x),y)\bigr)-\mathrm{Var}_x(M(x,y)),
 \qquad \bar\delta=\mathbb E_y\delta_y .
\]
The earlier [covariance results](covariance-corners.md) prove \(\delta_y\ge0\) for every column. There is a **single** row \(z\) such that the following integral residual has mean at most \(2\bar\delta\):
\[
 R_z(x,y)=\#\{i:H_i(p_i(x),y)\ne H_i(p_i(z),y)\}
                -\mathbf1[M(x,y)\ne M(z,y)].
\]
It is nonnegative on every cell. Its support consists exactly of row pairs \(x,z\) that change at least two block contributions at \(y\). To prove the mean bound, average first over anchors and use the squared-difference identity for variance. For each \(i\), every expression in this residual depends on the row only through \(p_i(x)\). A linear combination of the \(s\) pattern indicators therefore represents each column of \(R_z\), which gives \(\operatorname{rank}_{\mathbb R} R_z\le s\). The positive count uses exactly those same pattern labels. [ResidualUnambiguous.lean](ResidualUnambiguous.lean), [ResidualMean.lean](ResidualMean.lean)

Consequently one may take an error-support upper bound \(\varepsilon=2\bar\delta\). With \(2\bar\delta\le1/8\), the resulting corner exponent is \(O(\log^2(s+1)+1+s\bar\delta)\). In particular, a hereditary bound \(s\bar\delta=\mathrm{polylog}(r+2)\) gives polylogarithmic deterministic cost whenever the label count is quasipolynomial and the stated density bound holds. Establishing the structural hypotheses from rank alone remains open. [CovarianceDefectProtocol.lean](CovarianceDefectProtocol.lean)

## Other quantified forms

- **Approximation by one block.** If each column is determined by one of \(b\) public blocks outside at most \(e\) rows and every block has at most \(t\) patterns, choosing a basis before choosing the frequent pattern gives \(N\le t|L|+re\) and \(|Y|\le b|Q|\) for a corner of identical rows. The condition \(2re\le N\) suffices regardless of \(t\). For output columns with both colors on at least \(N/q\) rows, the one-block approximation also has a sharper error estimate. If \(B_y\) counts ordered pairs differing in multiple blocks, at most \(\lfloor(2q+1)B_y/N\rfloor\) rows are exceptional. [CleanBeforePatterns.lean](CleanBeforePatterns.lean), [BalancedCovarianceCorner.lean](BalancedCovarianceCorner.lean)
- **Profiles with a few mistakes.** If \(2re\le(k+1)N\), a basis-error mask and its row pattern identify equal rows on a rectangle retaining at least \(1/b\) of the columns and \(1/[2t\sum_{j=0}^k\binom rj]\) of the rows. This criterion also applies when the block-pattern counts make single-block prediction cheaper than counting all witnesses. [BasisProfileCorners.lean](BasisProfileCorners.lean), [BasisCovarianceCorners.lean](BasisCovarianceCorners.lean)
- **A common slab or a sparse integer profile.** If a column-wise bad-pair cap is \(B\), basis deletion makes the anchored count exact on a common slab after removing at most \(s\lfloor B/N\rfloor\) rows. A separate sparse integer argument counts basis profiles by stars and bars and gives a row factor \(4\binom{u+k}{k}\) with one quarter of the columns. [ResidualCoverProtocol.lean](ResidualCoverProtocol.lean), [SparseBasisZeroCorner.lean](SparseBasisZeroCorner.lean)
