# Rank descent from multiplicative relations between columns

Write \(S(x,y)=1-2M(x,y)\) for the sign matrix of a Boolean communication problem. Its real rank is at most \(\operatorname{rank}_{\mathbb R}M+1\). A public list of base columns \(c_i\), partner columns \(e_i\), and a row label \(\chi(x)\in\{-1,1\}\) certify a one-bit query when
\[
 S(x,e_i)=\chi(x)S(x,c_i)\qquad\text{for every }x,i.
\]
On a restricted input, Alice knows the row label. Bob can perform the transposed construction on another restriction.

## Partial matchings

Let \(h\) be the rank of the base columns and \(h+g\) the rank after adjoining their partners. Sending \(\chi(x)\) removes at least \(g\) rank on **each** branch. To see this, project the column space onto the rows with the announced label. The paired columns restrict to scalar multiples of the base columns, so the projection kills at least \(g\) dimensions on their joint span. The same loss holds on the full column space. The linear algebra works over any field and on arbitrary subcollections of either fiber. [MultiplicativeFoldRank.lean](MultiplicativeFoldRank.lean)

Suppose every positive-rank restriction either has a direct protocol of cost \(c\), or admits such pairs on one side with rank gain at least \(1/q\) of its sign rank. With \(1+\operatorname{rank}_{\mathbb R}M\le2^d\), the verified deterministic protocol costs at most \(q(d+1)+c\) bits. Each step has a public one-bit answer, and the rank contraction forces termination. [MultiplicativeFoldProtocol.lean](MultiplicativeFoldProtocol.lean)

A certificate can be found by counting. Take \(s\ge2\) independent sign columns whose unordered pairwise pointwise products take at most \(H\) distinct values. Some product occurs on at least \(s(s-1)/(2H)\) pairs. Two pairs with the same product cannot share just one endpoint. Their endpoints are columns from the independent family, so each pair contributes exactly one dimension of gain. If \(m_\chi\) denotes each product's multiplicity, the second-moment estimate also gives \(\max_\chi m_\chi\ge\sum_\chi m_\chi^2/\binom{s}{2}\). [FoldMatchCount.lean](FoldMatchCount.lean), [FoldSelector.lean](FoldSelector.lean)

For a concrete family, tensor any matrix of rank \(r\) with the two-by-two Hadamard matrix. The result has rank \(2r\) in characteristic other than two. Pair the two copies of each column. The row-copy label gives gain \(r\), and both resulting submatrices have rank exactly \(r\). The construction preserves sign-valued entries. [FoldMatchedColumns.lean](FoldMatchedColumns.lean)

## Full symmetry and unbalanced cuts

Suppose every column has a partner under the same nonconstant two-valued multiplier. The two row spans occupy distinct eigenspaces of the map on row vectors induced by the column partner map. The ranks of the two complete row classes therefore **add to the original rank**. The two classes may differ arbitrarily in size or rank. [FullMultiplierRank.lean](FullMultiplierRank.lean)

If each nonterminal rectangle admits a full symmetry of this kind on at least one side, its deterministic protocol costs at most \(4(d+c)+1\) bits. Here a terminal rectangle may use any protocol costing at most \(c\). Before balancing, the protocol tree has at most \(2^c\operatorname{rank}S\) leaves when \(\operatorname{rank}S>0\). This follows by adding child leaf counts. The standard two-party protocol-balancing lemma then converts a tree with at most \(2^a\) leaves into an equivalent protocol of depth at most \(4a+1\). [FullMultiplierProtocol.lean](FullMultiplierProtocol.lean), [RankAdditiveProtocol.lean](RankAdditiveProtocol.lean), [ProtocolBalance.lean](ProtocolBalance.lean), [protocol-balancing lemma](https://www.cs.utoronto.ca/~toni/Courses/CommComplexity2022/Lectures/deterministic-cc.pdf)

## Low-rank errors in the partner map

A partner rule on every column may have errors on arbitrarily many cells. Define its defect matrix by
\[
 E(x,y)=S(x,p(y))-\chi(x)S(x,y).
\]
The intersection of the two child row spans lies in the row span of \(E\). Indeed, for a row vector \(v\) in that intersection, the error span contains both \(Tv-b_0v\) and \(Tv-b_1v\), where \(T\) is precomposition by the partner map and \(b_0\ne b_1\) are the multiplier values. Their difference is a nonzero scalar times \(v\). Thus child ranks \(r_0,r_1\) satisfy \(r_0+r_1\le r+\operatorname{rank}E\). The same inclusion holds for an arbitrary fixed linear operator on the row vectors. [AlmostMultiplierRank.lean](AlmostMultiplierRank.lean)

Suppose that every restriction of signed rank greater than \(w+1\) either has a direct \(c\)-bit protocol, or has a multiplier on one side meeting both conditions below.

- The full partner rule has defect rank at most \(w\).
- An exact partial matching for the same multiplier has strictly positive rank gain. Its pairs may differ from the full partner rule.

The deterministic cost is at most
\[
 4\bigl(d+\max(c,w+3)\bigr)+1 .
\]
The exact pairs force both children to have rank strictly below the parent. Together with \(r_0+r_1\le r+w\), this makes \(\max(1,r_0-w)+\max(1,r_1-w)\le\max(1,r-w)\) whenever \(r>w+1\). This integer weight bounds the number of terminal regions. Small signed rank gives a direct protocol on any remaining rectangle. [AlmostMultiplierProtocol.lean](AlmostMultiplierProtocol.lean), [RankOverlapBudget.lean](RankOverlapBudget.lean), [SignedRankTerminal.lean](SignedRankTerminal.lean)

The unrestricted Log-Rank Conjecture still requires a structural existence argument. The theorems give ways to recognize rank-decreasing tests directly in the matrix. It remains open whether arbitrary hard restrictions admit enough independently matched pairs, a sufficiently low-rank defect, or another inexpensive protocol. A related notion of folding has been studied for the Fourier support of XOR functions. The hypotheses here are stated for columns or rows of arbitrary sign matrices. [Mande and Sanyal](https://arxiv.org/abs/2008.00266)

## Defect proportional to exact rank gain

Let \(g>0\) be the exact paired-column rank gain, \(u\) the rank of the full partner rule’s defect, and \(k\ge1\) an integer. The condition \(u\le w+(k-1)g\) gives deterministic cost at most \(4(kd+\max\{c,w+3\})+1\) when each section of sign rank greater than \(w+1\) supplies such a certificate on either side or a direct \(c\)-bit protocol. The absolute defect may grow with the parent rank. For child ranks \(a\le b\) and parent rank \(r\), the exact pairs give \(g\le r-b\) and the defect gives \(a+b\le r+u\). Together these imply \(a\le w+k(r-b)\). The weight \(\max\{1,r-w\}^{k}\) pays for the sum of the two child weights, so balancing the resulting protocol tree gives the stated bit bound. [RelativeMultiplierProtocol.lean](RelativeMultiplierProtocol.lean) · [RelativeRankBudget.lean](RelativeRankBudget.lean)

## Partial pairs spanning most of the row space

Suppose a collection of row pairs agrees on one set of columns and has opposite signs on its complement. Let \(t_+\) be the rank of the row sums and \(t_-\) the rank of the row differences. The sums and differences have disjoint supports. Their joint span equals the span of all paired endpoints, so that span has rank \(t_++t_-\). When Bob announces the side containing his column, the ranks of the two children are at most \(r-t_-\) and \(r-t_+\). If both witness ranks are positive and the paired endpoints span at least \(r-w\) dimensions, this gives strict descent with child ranks summing to at most \(r+w\). There is no required partner choice for the remaining rows. The same proof applies after transposition, and a hereditary choice or a \(c\)-bit terminal gives cost \(4(d+\max\{c,w+3\})+1\). The theorem also detects pairs of parallel row differences with midpoint span at least \(r-w-1\), under its explicit nonzero conditions. [ParallelChordRank.lean](ParallelChordRank.lean)
