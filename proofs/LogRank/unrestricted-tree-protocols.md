# Tree protocols with unrestricted field choices

The [rank-history analysis](prime-rank-history.md) improves the cubic dependence on the rank bit length to a subquadratic one.

## A row tree with a different field on every edge

Let $M$ be a finite binary matrix of real rank $r$ and $d=\lceil\log_2(r+1)\rceil$. Fix a binary tree covering the row labels. At every edge suppose that **some field** gives an intersection of dimension at most $w$ between the spans of the rows on the two sides. Every span uses all original columns. Fields may be chosen independently, and the bit bound is independent of the number of fields used.

Put $T=32(8d^2+1)(d+1)$. Then

$$N_{\rm rows}(M)\le 3^T2^{2w+1},\qquad D(M)\le 2T+2w+2.$$

Alice sends the index of her full row profile, and Bob announces the entry. This gives one-way cost $O((1+d)^3+w)$ with a final public answer bit. The result applies to arbitrary column sets. With one fixed field, the earlier profile bound linear in rank at fixed $w$ is sharper. [Unrestricted row theorem](UnrestrictedRowBranch.lean) · [Transfer from arbitrary fields](AdaptiveUnrestrictedBranch.lean) · [Fixed-field bound](row-branch-protocol.md)

To see where the rank drop occurs, start with any current row subset. A tree edge puts at least a third of those labels on each side. In its certifying characteristic, the sum of the two child ranks is bounded by the current rank plus $w$. If the current rank exceeds $2w+1$ in every prime characteristic, one child retains at least a third of the labels and at most three quarters of the rank in this characteristic. Iterate with arbitrary new prime choices. An integer determinant bounds the number of different primes that can remain deficient before the real rank must decrease. Start the recursion with one actual label per distinct full row profile. Since every column remains, distinct profiles stay distinct at the terminal stage, where some field bounds their number by $2^{2w+1}$. The retained density yields the stated global profile count. [Row-profile counting proof](DensePrimeRowProfiles.lean) · [Determinant bound](dense-prime-corners.md)

Alice may send an initial row class in $a$ bits, followed by a conditional column class from Bob in $b$ bits. Each resulting nonempty rectangle can then choose which player has a suitable width-$w$ tree, which tree to use, and which field to use on each edge. The total depth is at most $a+b+2T+2w+2$. [Adaptive protocol](AdaptiveUnrestrictedBranch.lean)

For a specified cut, the exceptional characteristic can be essential. Given any prime $p$ and any $N$, a binary matrix has a row cut whose two row spans intersect in dimension zero over $\mathbb F_p$ and dimension $N$ over every other prime field and over $\mathbb R$. Append the coordinate row $e_1$ to $J_{p+1}-I_{p+1}$ and take $N$ independent copies. In characteristic $p$, the clique rows span the sum-zero hyperplane, and $e_1$ supplies the missing direction. In all other characteristics those rows already span the full space. The comparison fixes this cut and allows other decompositions of the matrix. [Cut witness](PrimeCutWidthWitness.lean)

## A different condition using only the crossing blocks

Now take a binary tree on row and column labels. Its two crossing blocks at a cut consist of the rows on one side and columns on the other, in either orientation. Suppose both crossings at every edge have deterministic cost at most $b$. Then

$$D(M)\le8(b+d+4)(d+1)+2.$$

Indeed, for any rectangular restriction with at least two rows, one edge splits its row set with at least one third of the rows on either side. At least one half of its columns lie on one side. The opposite rows give a crossing of area at least one sixth of the current rectangle. A local protocol of cost $b$ supplies a monochromatic subrectangle of relative area at least $1/(6\cdot2^b)$. The single-field dense-corner protocol gives the bound. This argument needs only a tree covering the row labels and crosses of bounded cost, without an additional algebraic assumption on the cut. [Crossing-density theorem](TreeCrossDensity.lean)

If each oriented crossing has **either** row or column VC dimension at most $v$, it costs at most $dv+1$ bits. The choice may differ between the two crossings of the same edge. Consequently

$$D(M)\le8(dv+d+5)(d+1)+2.$$

This last criterion is entirely combinatorial apart from the original real-rank bound. [VC trace bound](LocalVCProtocol.lean) · [Protocol from low-VC crossings alone](TreeCrossDensity.lean)

The arbitrary-matrix question remains whether sufficiently cheap crossing blocks or dense rank-dropping corners always exist. A universal one-way row bound is already excluded by complete subset incidence. The tree results supply positive classes of interactive and one-way protocols.
