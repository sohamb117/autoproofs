# Adaptive protocols from one-sided cuts and span intersections

Let $M$ be a finite binary matrix of real rank $r$. A public binary tree covers its row and column labels. Each edge partitions the labels into two sides. Write the resulting four blocks as $A,B,C,D$ in reading order. The players hold a row and a column and must compute the entry. All bounds below are worst-case deterministic bit costs.

## One low-rank crossing

Suppose that at each edge one of $B,C$ has rank at most $w$ over a fixed field $K$, and the other has a protocol of cost at most $b$. The low-rank direction may vary with the edge. If $r\le w+2^d$, then

$$D(M)\le 4d+\max\{w+2,b\}.$$

[OneSidedCutRank.lean](OneSidedCutRank.lean) proves the inequality $\operatorname{rank} A+\operatorname{rank} D\le\operatorname{rank} M+\min\{\operatorname{rank} B,\operatorname{rank} C\}$ by comparing kernels of restriction maps on nested row spaces. It applies again after any restriction of the current rows and columns. Thus the two diagonal children have total excess rank, truncated at zero above $w$, at most their parent's excess rank. [CentroidProtocol.lean](CentroidProtocol.lean) and [RankCentroid.lean](RankCentroid.lean) give a protocol for any monotone nonnegative integer measure with this property and cheap terminal cases. They find a vertex separating three regions, each of at most half the current measure. The players exchange four bits indicating their regions. If these differ, one original edge separates the inputs and a crossing protocol finishes. If they agree, they recurse on that region. The crossing cost is charged only once. [OneSidedProtocol.lean](OneSidedProtocol.lean) specializes the recursion to rank and to crossings with few distinct rows or columns.

There is a combinatorial way to bound $b$. If a crossing has row-support VC dimension at most $v$ and rank $s$ over a field, it has at most $(s+1)^v$ different rows. A basis of columns determines the row, and the Sauer–Shelah lemma bounds the number of distinct traces on the basis. The same conclusion applies to columns after transposition. Consequently, if the other crossing has either row or column VC dimension at most $v$ at each edge, and $r+1\le 2^\ell$, then

$$D(M)\le 4d+\max\{w+2,\ell v+1\}.$$

[LocalVCProtocol.lean](LocalVCProtocol.lean) proves the trace bound and the deterministic protocol. [OneSidedIncidence.lean](OneSidedIncidence.lean) gives an explicit strict improvement over requiring both crossing ranks small. For complete subset incidence on $n\ge 1$ coordinates there is a tree with one zero crossing rank at every edge over every field, and the other crossing costs at most $\lceil\log_2 n\rceil+1$ bits. Every covering tree with both crossing ranks at most $w$ satisfies $n\le 2w+2$.

## Changing the field or the side

Fix a finite nonempty list of $k$ pairs, each consisting of a field and a choice of rows or columns. At each edge, suppose one pair has the following property. For a row choice, the spans of the rows on the two sides intersect in dimension at most $w$, measured on all original columns over that field. A column choice uses all original rows. Each of the two crossing blocks is assumed to admit a protocol of cost at most $b$. The crossing ranks may both be large. If the rank over field $i$ is at most $w+2^{d_i}$, then

$$D(M)\le 4\sum_i d_i+\max\{w+2,b\}.$$

On a currently restricted rectangle, use the product over all pairs of their truncated excess ranks. Each factor measures a restricted set of rows on **all original columns**, or vice versa. Every factor decreases weakly on both children. The pair certifying the current edge bounds the sum of its two child factors by the parent factor. Thus the same sum inequality holds for the product, even as the certifying field and side change. If the product is at most one, one factor certifies a local rank of at most $w+1$. [SpanOverlapCut.lean](SpanOverlapCut.lean), [SpanOverlapProtocol.lean](SpanOverlapProtocol.lean) and [FieldChoiceProtocol.lean](FieldChoiceProtocol.lean) prove the intersection and product bounds.

If each crossing has either row or column VC dimension at most $v$, then $b=\ell v+1$ works. Since integer-matrix rank over any field is bounded by real rank, one can take every $d_i=d$ for $r\le w+2^d$. This gives $4kd+\max\{w+2,\ell v+1\}$ in `LocalVCProtocol.changing_fields`.

[SpanOverlapWitness.lean](SpanOverlapWitness.lean) explains why the proof retains the original coordinate space. An explicit rank-$2n$ matrix has independent rows, so its row spans on disjoint sides intersect trivially. Its tree has short crossing protocols. After deleting private columns, one edge gives the four blocks $I_n,I_n,I_n,I_n$. Their ambient restricted matrix and each of its four blocks have rank $n$. The diagonal-rank inequality with additive defect $w$ requires $w\ge n$ on this tree. The separation concerns this fixed tree.

## Scope and remaining question

Both constructions give polylogarithmic communication when the listed parameters are polylogarithmic in $r+1$. A general proof would need to find appropriate decompositions, or give a cheap interactive protocol for crossings outside these certificates. For example, separating all row leaves from all column leaves gives one zero crossing rank for every matrix, but the opposite crossing can be the full input problem. The existence of a polylogarithmic decomposition or another mechanism for those crossings remains open here.

The statements use `UniversalCompletion.Protocol`, whose leaves output the computed matrix entry. All ten modules were checked against Lean 4.19.0 and the repository's pinned mathlib.
