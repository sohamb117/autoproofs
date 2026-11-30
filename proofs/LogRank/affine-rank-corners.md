# How large can a rank-halving corner be?

For every prime $m\ge41$, there is an explicit binary matrix of rank $r=m^2$ over every field with the following bounds at its root.

| Quantifiers | Fraction of the matrix |
|---|---|
| For every field $K$, every rectangle of $K$-rank at most $r/2$ | At most $80/m$ |
| One rectangle whose rank is at most $r/2$ simultaneously over every field | At least $1/(3m)$ |

Thus the largest possible fraction is $\Theta(1/\sqrt r)$ along this family, even when a rectangle may choose its field. The communication complexity is $O(\log r)$. [Upper bound on area](AffineCornerBarrier.lean) · [Matching slab](AffineLineSlab.lean) · [Direct protocol](AffineLineProtocol.lean)

## Construction

Split the slopes of the affine plane $\mathbb F_m^2$ into two sets, each containing at least $m/3$ slopes. Alice chooses a line with a slope from the first set and marks any subset of its $m$ points. Bob does the same using a slope from the second set. The output is one exactly when their marked sets meet. Distinct slopes give a unique intersection point of the two lines.

The matrix factors through $m^2$ point coordinates over every field. Singleton markings on both sides yield a full identity minor. The same point coordinates form a disjoint cover of the 1-entries by $r$ rectangles. In the direct protocol, Alice names her line. Bob returns the abscissa of the intersection if he marked it, or a symbol for no marked intersection. Alice announces the answer. This takes at most $\lceil\log_2(m^2)\rceil+\lceil\log_2(m+1)\rceil+1$ bits. A single line has $2^m$ possible markings that give distinct full profiles, since an opponent can probe any point by marking only that point. [Matrix and exact rank](AffineLineMatrix.lean) · [Profile count](AffineLineProfiles.lean) · [Protocol](AffineLineProtocol.lean)

## Why dense restrictions retain rank

If a rectangle retains at least $1/f$ of the entries, each player retains at least $1/f$ of their labels. Fix any field $K$. Choose a coordinate set $J$ of size equal to the rank of Alice’s restricted point-incidence matrix so that its rows are determined by their values on $J$. A line $\ell$ contributes at most $2^{|J\cap\ell|}$ rows. Consequently, at least one in $2f$ of her available lines contains at least $m-(f+1)$ points of $J$. [Coordinate choice and counting](LineCubeSpan.lean) · [Counting lemma](LinePacking.lean)

Write $b$ for the number of these lines and $c=f+1$. Their intersections with $J$ give at least $b(m-c)$ incidences when $c\le m$. Distinct lines share at most one point. Cauchy–Schwarz on the number of incidences per point yields $b(m-c)^2\le |J|(m+b)$. Using $b\ge m^2/(6f)$ gives row-rank deficiency at most $(8f+2)m$. Applying the same estimate to Bob and using the rank inequality for a matrix product gives, in every field,

$$
\operatorname{rank}_K M[P,Q]\ \ge\ m^2-(16f+4)m.
$$

In particular, losing at least a $1/q$ fraction of the root rank requires $20qf\ge m$. Conversely, choosing one slope and retaining every mask on half the parallel lines of that slope uses at most half of the point coordinates and keeps at least one row in $3m$. The lower estimate on rank also survives deleting duplicate rows and columns. With one representative per profile on each side the corresponding deficiency is at most $(64f+4)m$ for $m\ge3$. [Rectangle bound](AffineLineDensity.lean) · [Product inequality](RankProductDeficit.lean) · [Profile representatives](AffineLineTwinFree.lean)

## Consequence for rank descent

For any fixed $f,q,w$, there are arbitrarily large examples where the root rank exceeds $w$ in every prime characteristic and every $1/f$-dense rectangle retains more than a $1-1/q$ fraction of that rank over every field. For fixed $q$, the reciprocal density therefore needs at least $\tfrac12\log_2 r-O(1)$ bits on this family. [Negation of the hereditary condition](AffineCornerBarrier.lean) · [Earlier sufficient condition](dense-prime-corners.md)

For this family, every restriction whose rank exceeds one in every prime field contains a rank-halving rectangle of relative area at least $1/(8m^2(m+1))$. Restrict the direct protocol, retain a largest monochromatic leaf and use the fact that a constant matrix has rank at most one. This gives an inverse-polynomial density guarantee for the entire recursion. [Hereditary positive bound](AffineHereditaryCorners.lean)

Inverse-quasipolynomial density therefore remains possible. A short direct protocol can also terminate at this root. Whether every binary matrix admits a hereditary rank descent at density $2^{-(\log r)^{O(1)}}$ remains open. Nisan and Wigderson recorded a sufficient criterion for real rank at this scale following their Theorem 2. [On Rank vs. Communication Complexity](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/NOAM/RANK/journal.pdf)
