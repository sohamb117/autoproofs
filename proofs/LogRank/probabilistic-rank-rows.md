# Exact protocols from probabilistic rank

Let \(M:X\times Y\to\{0,1\}\) have rank \(r\) over a field \(K\). Suppose a finite nonempty uniform family of matrices \(B_j\) over \(K\) satisfies \(\operatorname{rank}_K B_j\le t\) for every \(j\), and
\[
 \Pr_j[B_j(x,y)\ne M(x,y)]\le\varepsilon
 \qquad\text{for every }(x,y).
\]
Members of the family may repeat. This is the finite uniform form of probabilistic rank. The approximants may take arbitrary field values. [Alman and Williams](https://arxiv.org/abs/1611.05558)

**If \(2\varepsilon r\le e+1\) for an integer \(e\ge0\), the number of distinct rows of \(M\) is at most**
\[
 2^{t+1} W(r,e),\qquad W(r,e)=\sum_{j=0}^{e}\binom rj\,2^j.
\]
Alice can send an exact row label, then Bob can announce the output. The total communication is at most \(t+\lceil\log_2 W(r,e)\rceil+2\) bits. In particular \(\varepsilon r\le1/2\) gives \(t+2\) bits. One may always take \(e=\lfloor2\varepsilon r\rfloor\). The elementary estimate \(W(r,e)\le[2(r+1)]^e\) gives a communication bound of \(O(t+1+\varepsilon r\log(r+1))\). [ProbabilisticRankRows.lean](ProbabilisticRankRows.lean)

## Proof

Select one representative of each distinct row, then select \(r\) basis columns. The restricted table still distinguishes all representatives. The same entrywise error guarantee holds on this table. Averaging over family members gives one \(B\) with average number of errors per representative at most \(\varepsilon r\). At least half the representatives have at most \(e\) errors, since each excluded row contributes at least \(e+1\). [ProbabilisticRankAverage.lean](ProbabilisticRankAverage.lean), [ProbabilisticRankRows.lean](ProbabilisticRankRows.lean)

Fix the set \(S\) of incorrect coordinates and write \(|S|=j\). Off \(S\), the relevant rows agree with \(B\), so their distinct binary projections number at most \(2^t\). On \(S\) there are at most \(2^j\) binary patterns. Summing over error sets of size at most \(e\) gives the bound on row labels. The proof works for both finite and infinite fields. [ApproximateBinaryPatternCount.lean](ApproximateBinaryPatternCount.lean)

## Consequence for the structural question

For the index matrix \(M(x,i)=x_i\) on \(\{0,1\}^n\times[n]\), the representative count is \(2^n\). Every finite uniform family over any field with pointwise error \(\varepsilon\le1/(2n)\) therefore has maximum rank at least \(n-1\). The index protocol costs \(\lceil\log_2 n\rceil+1\) bits. Thus a uniform promise of small probabilistic rank at this precision would exclude an easy family. An argument for the Log-Rank Conjecture still needs a way to handle restrictions with large probabilistic rank, including cases where the two parties have many distinct inputs. [ProbabilisticRankIndex.lean](ProbabilisticRankIndex.lean), [RankWidthIncidence.lean](RankWidthIncidence.lean)

The family also supplies local approximations for the earlier rank-descent construction. If every residual \(M-B_j\) has rank at most \(u\), averaging on any submatrix gives a rank-\(t\) approximant at entrywise error density at most \(\varepsilon\) there. For \(\varepsilon\le1/8\), \(k\ge16\varepsilon u\) and \(2^d\ge1+\operatorname{rank}_{\mathbb R} M\), the resulting recursive protocol costs at most \(8(k+d+3)(d+1)+2t+2\). Its terminal rank threshold is \(2t+1\). [ProbabilisticRankProtocol.lean](ProbabilisticRankProtocol.lean), [minor-frequency-corners.md](minor-frequency-corners.md)
