# Adaptive protocols from product-rank ratios

For a Boolean communication matrix \(M\), write \(S=1-2M\) and \(P(S)_{(x,x'),y}=S_{xy}S_{x'y}\). Let \(K\ge1\), and choose \(d\) with \(2^d\ge1+\operatorname{rank}_{\mathbb R}M\). Suppose each rectangular restriction of sign rank \(r>1\) has a direct \(c\)-bit protocol or satisfies
\[
  \min\{\operatorname{rank}P(S'),\operatorname{rank}P((S')^\top)\}\le Kr,
\]
where \(S'\) is the restricted sign matrix. The deterministic communication cost is at most
\[
  4\big((4K+1)d+\max\{c,3\}\big)+1.
\]
The smaller orientation may change after any answer. With fixed \(K\) and logarithmic terminal cost, every rectangle contains a monochromatic subrectangle of inverse-polynomial relative area in the original rank. [Protocol](MomentRatioProtocol.lean) · [Rectangle theorem](MomentRatioCorners.lean)

## Why the query pays for both children

In the chosen orientation of a matrix of rank greater than one, two rows have a nonconstant disagreement bit. Otherwise all rows would be signed copies of a fixed row. The column holder can report whether those two rows disagree at the actual column. Both answers occur. Let \(a,b\) be the resulting child ranks, \(t\) the parent product rank in the chosen orientation, and \(u,v\) the child product ranks. Then
\[
 u+b\le t,\qquad v+a\le t.
\]
To see the first inequality, normalize at the first row and restrict degree-two Boolean observations to the first fiber. The kernel contains a copy, as measured by dimension, of the degree-one observations on the opposite fiber. Multiply each observation by the query bit or its complement to make it vanish on the first fiber. Restriction and rank-nullity give the bound. The same reasoning applies to degrees \(j+1\) and \(j\) for every \(j\ge0\). [Disagreement query](MomentRatioStructure.lean) · [Degree descent](MomentQueryDescent.lean)

If \(t\le Kr\), these crossed inequalities imply \(a u^K+b v^K\le rt^K\). The product rank in the opposite orientation can only decrease on restriction. Consequently the positive integer
\[
 \max\{1,r(\operatorname{rank}P(S'))^K(\operatorname{rank}P((S')^\top))^K\}
\]
pays for the sum of both child weights. Either product rank is at most \(r^2\), so the root weight is at most \(2^{(4K+1)d}\). Balancing the resulting protocol tree gives the communication bound. [Integer inequality](MomentRatioBudget.lean) · [Product rank bound](MomentRatioStructure.lean)

The converse gives a structural witness for every matrix whose deterministic cost exceeds the displayed budget. One rectangle remains harder than \(c\) bits, has sign rank \(r>K\), and has both row- and column-product ranks greater than \(Kr\). The two inequalities hold on the same rectangle. Proving that all sufficiently hard matrices admit cheaper interaction or violate one of these simultaneous growth conditions remains open. [Hard submatrix theorem](MomentRatioCorners.lean)

## A fixed-size test for one-way communication

Fix an anchor row. If every section on the anchor and \(s>0\) other rows has product rank strictly below \(1+s+\binom{s}{2}\), the columns can be named and the output announced using \((s-1)\lceil\log_2 r\rceil+2\) bits, with \(r\) the full sign rank. In particular, a ratio of at most \(K\) on anchor-containing sections of exactly \(2K+1\) rows suffices with \(s=2K\). Only one row-set size needs to be tested. Every retained standard monomial of degree \(s\) would supply \(2^s\) original columns realizing all sign patterns after normalization; the corresponding section has rank exactly \(1+s\) and product rank exactly \(1+s+\binom{s}{2}\). [Original-column witnesses](MomentShattering.lean) · [Section ranks](ShatteredMomentSection.lean) · [One-way protocol](ThinRowMomentProtocol.lean)

## Choosing both a degree and a speaker

Let \(R_j(S')\) denote the rank of the matrix with rows indexed by ordered \(j\)-tuples of rows of \(S'\), and entries equal to the products of those \(j\) signs. Fix \(L\ge1\). Each hard restriction may now supply a \(c\)-bit terminal or any one degree \(1\le j\le L\) and either orientation \(A=S'\) or \(A=(S')^\top\) satisfying \(R_{j+1}(A)\le K R_j(A)\). The verified communication bound is
\[
 4\left(2L\bigl(L+K(L+1)\bigr)d+\max\{c,3\}\right)+1.
\]
In particular, polylogarithmic \(K,L,c\) suffice. The question on the chosen side remains the disagreement of two actual rows; the degree controls how the proof pays for that question. [Adaptive protocol](AdaptiveMomentProtocol.lean)

At the chosen degree, the two child values of \(R_jR_{j+1}^K\) sum to at most the parent value by degree descent. Every other degree and orientation can only decrease. Multiplying the positive weights \(\max\{1,R_j R_{j+1}^K\}\) over both sides and all \(L\) degrees gives one additive leaf budget for the whole tree. The general estimate \(R_j(A)\le(\operatorname{rank}A)^j\) bounds its initial value. [Product-rank inequalities](MomentRankPowers.lean) · [Combining the budgets](MomentMenuBudget.lean)

Consequently, a matrix exceeding this communication bound contains a single restriction harder than \(c\) bits on which \(R_{j+1}>K R_j\) for every \(1\le j\le L\), simultaneously for rows and columns. Selecting a separate restriction for each degree would give a weaker conclusion. [Simultaneous witness](AdaptiveMomentProtocol.lean)
