# An adaptive log-rank protocol from a tree decomposition

Let $M$ be a finite Boolean matrix with real rank $r$. Put its row and column labels at the leaves of a binary tree. Choose a field $K$. For every tree edge, suppose both crossing submatrices have rank at most $w$ over $K$. One crossing submatrix has rows on the descendant side and columns outside it. The other has the reverse placement. The usual rank-width of the bipartite adjacency graph over $\mathbb F_2$ is a sufficient bound for $w$, since each of these blocks, up to transpose, is a submatrix of the adjacency cut. A subcubic decomposition can be rooted by subdividing any edge. [Rank-width background](https://www.sciencedirect.com/science/article/pii/S0166218X16303705)

**There is a public deterministic protocol of depth**
$$
D(M)\le 3w+4\lfloor\log_2(r+1)\rfloor+6.
$$
More precisely, $D(M)\le 4d+3w+2$ whenever $r\le3w+2^d$. Thus a width bound polynomial in $\log(r+1)$ proves the Lovász–Saks bound on this class. Measuring the crossing ranks over a finite field still gives the guarantee in terms of the real rank. The integer minor that witnesses rank over the finite field remains nonzero over the reals. [Protocol](RankWidthProtocol.lean) · [Rank comparison](IntegerRankReduction.lean)

## Where the rank drops

On the current rectangle, select $s$ independent rows that form a basis over $K$, where $s$ is that rectangle’s rank over $K$. Mark their leaves in the original tree. When $s\ge2$, some edge leaves between $s/3$ and $2s/3$ marked labels on each side. A fresh edge may be selected at each stage, with the input rectangle and its chosen basis known to both players. [Balanced edge](RankWidthTree.lean)

Alice and Bob each send one membership bit. If their inputs lie on opposite sides, their cell has rank at most $w$. If they lie on the same side, restrict the spanning rows to the surviving columns. At most $2s/3$ of the basis rows are on their side. All the other restricted basis rows come from the opposite crossing block, whose span has dimension at most $w$. Thus the diagonal cell has rank at most $2s/3+w$. [Rank drop](RankWidthDrop.lean)

The positive excess $s-3w$ contracts by a factor of at most $2/3$ at each continuing cut. Two cuts therefore at least halve it. Once $s\le3w+1$, one player sends the entries at the spanning coordinates and the other announces the answer. This proves the stated bit count. The same proof works when an independently known cheap protocol handles a high-rank cell, or when a different rank-reducing cut is selected from scratch in each rectangle. [Adaptive recursion](RankCutProtocol.lean)

## Monochromatic rectangles and conditional decompositions

Inside any nonempty restriction of real rank $r_C$, some monochromatic rectangle has relative area at least
$$
\frac{1}{64\,2^{3w}(r_C+1)^4}.
$$
The denominator uses the rank of the actual restriction. Follow the larger input class at every node of its deterministic protocol. Each bit keeps at least half of the current pairs, and at a leaf the output is constant. [Rectangle theorem](RankWidthProtocol.lean) · [Protocol-to-rectangle proof](ProtocolRectangle.lean)

The original matrix may also carry short preliminary labels. Alice sends $a$ bits and Bob sends $b$ bits, possibly using Alice’s label to choose his reply. If each resulting rectangle admits its own width-$w$ tree, the depth increases by at most $a+b$. This permits different decompositions in different transcript cells. [Conditional decomposition theorem](RankWidthProtocol.lean)

## The remaining obstruction

Consider all subsets of $r$ coordinates as rows, with the coordinates as columns. The entry tests membership. Its rank over every field is exactly $r$, and Bob can name a coordinate for a total public-output cost of $\lceil\log_2 r\rceil+1$ when $r\ge1$. Every tree as above satisfies $r\le2w+2$.

To see the width lower bound, balance all $2^r$ rows across an edge. Each side contains at least one third of the rows. If a crossing block uses $b$ opposite coordinates and has rank at most $w$, it has at most $2^w$ distinct row profiles there. Values on the remaining $r-b$ coordinates yield at most $2^{r-b}$ possibilities per profile. The selected side therefore has at most $2^{w+r-b}$ rows, forcing $b\le w+1$. Applying this to both sides gives $r\le2w+2$. [Verified example](RankWidthIncidence.lean)

This example rules out assigning every low-rank matrix a single tree of polylogarithmic width. Extending the protocol to arbitrary matrices would require a different structural input, such as a cheap adaptive way to find a rank-decreasing cut or to finish the current high-width cell. The unrestricted conjecture remains open.

## Verification

The seven Lean modules compile with the repository’s Lean 4.19 toolchain.

```bash
lake build proofs.LogRank.RankWidthIncidence
```
