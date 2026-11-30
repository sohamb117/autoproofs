# Independent deletions in a 22-product formula

Let \(\sum_{t=1}^r A_t\otimes B_t\otimes C_t\) be an exact 3×3 matrix multiplication formula with nonzero terms over \(\mathbb C\) or \(\mathbb Q\). On its term indices draw a directed edge \(u\to t\) whenever \(C_tA_u\ne0\). If \(r\le22\), this graph stays **strongly connected after deleting any collection of indices whose middle factors \(B_t\) are linearly independent**. The same holds on the other two axes by cycling \(A,B,C\). In particular one may delete any single term, or as many as nine terms with independent middle factors. Empty or singleton remaining graphs require no path test.

## The cut condition for every subspace

View the matrices as maps \(A_t:Y\to X\), \(B_t:Z\to Y\), \(C_t:X\to Z\) on three-dimensional index spaces. For every nonzero proper \(U\subset X\), define its crossing set by

\[
D_U=\{t:\operatorname{im}A_t\not\subseteq U\text{ and } C_t(U)\ne0\}.
\]

Choose a complement \(V\) of \(U\). Projecting the first tensor factor to maps into \(V\cong X/U\) and restricting the last factor to inputs in \(U\) gives a zero block of the target. Thus

\[
\sum_{t\in D_U} (\pi_{X/U} A_t)\otimes B_t\otimes (C_t|_U)=0.
\]

Both outer factors are nonzero for each indexed term. If the \(B_t\) on \(D_U\) are independent, applying their dual coordinate forms separately forces \(D_U\) to be empty. More generally every \(B_t\) in a nonempty crossing set lies in the span of the other middle factors in the set.

If \(D_U\) is empty, project the multiplication tensor separately to the two diagonal blocks for \(U\) and \(V\). A term active on both would have \(C_t(U)\ne0\) and \(\pi_V A_t\ne0\), contrary to emptiness. The disjoint sets of active products must therefore compute \(\langle1,3,3\rangle\) and \(\langle2,3,3\rangle\), in some order. The first has rank nine by its nine-dimensional flattening. The second has complex border rank fourteen. Ordinary rational and complex rank are at least fourteen. Consequently \(r\ge9+14=23\). This proves that the crossing set of every line and plane must be nonempty and dependent at length at most 22. No restriction is placed on axis rank sums. [Rectangular border-rank theorem](https://doi.org/10.1017/fmp.2023.14)

The coordinate proof in Lean defines the rectangular multiplication tensor, restricts a formula to the active terms in a chosen block, and proves that independent crossing terms cancel separately. Its `independent_separator_bound` combines these facts with the two rectangular lower bounds supplied as hypotheses. It also proves that if the two block ranks are at least \(k,l\), then at least \(k+l-r\) terms must serve both diagonal blocks. [Lean proof](RestrictionCuts.lean)

## Directed vertex cuts

Delete a collection \(H\) with independent middle factors. If the remaining graph with at least two vertices were not strongly connected, choose a nonempty proper sink component \(S\). Put \(U=\sum_{u\in S}\operatorname{im} A_u\). This subspace is nonzero. For every remaining \(t\notin S\), the lack of an edge out of \(S\) gives \(C_tU=0\). At least one such nonzero \(C_t\) exists, so \(U\) is proper. Each \(u\in S\) has image in \(U\), which gives \(D_U\subseteq H\). The preceding condition rules this out for \(r\le22\). This proof includes formulas with repeated or proportional factor matrices.

Taking \(H=\varnothing\) also shows that the operators \(A_t M C_t\), for all \(t\) and all intermediate linear maps \(M:Z\to Y\), have no common nonzero proper invariant subspace in \(X\). Invariance of \(U\) under every such operator is precisely \(D_U=\varnothing\).

## Distinct middle-factor directions and short paths

The deletion theorem also holds when the **distinct projective lines** of the deleted middle factors are independent. Arbitrarily many terms from each selected line may be removed. To prove this, consider a crossing set with independent distinct middle-factor lines and group the crossing terms by line. The vanishing off-diagonal tensor splits by these independent directions. In a group of size \(n\), absorb middle-factor scalars into the first factors and write the sum of the remaining endpoint pairs as a matrix product through an \(n\)-dimensional space. If the endpoint blocks are \(A_U,A_V,C_U,C_V\), the off-diagonal equation gives \(A_VC_U=0\). The two diagonal matrices in this group then satisfy

\[
\operatorname{rank}(A_UC_U)+\operatorname{rank}(A_VC_V)
\leq \operatorname{rank}C_U+\operatorname{rank}A_V\leq n.
\]

Each unit of diagonal matrix rank gives one tensor product with the group's common middle factor. The group serves the two restrictions using at most its original number of products. Every noncrossing term already serves at most one. The two rectangular lower bounds again give \(r\ge23\). Every crossing set at length at most 22 must consequently contain at least three distinct, dependent middle-factor directions. The exhaustive checker below uses this stronger test. [Lean rank inequality](CrossingRanks.lean)

After any allowed deletion, let \(U_k\) be the span of the images of first factors reachable from a surviving vertex \(u\) in at most \(k\) edges. Every nonzero proper \(U_k\) strictly expands at the next step. Otherwise each surviving \(t\) with \(C_t U_k\ne0\) has \(\operatorname{im} A_t\subseteq U_k\); all crossing indices would have been deleted. Therefore \(\dim U_k\ge\min(3,\operatorname{rank}A_u+k)\). Once \(\dim U_k>3-\operatorname{rank} C_t\), some reached image has nonzero product with \(C_t\). For any two surviving vertices this gives

\[
\operatorname{dist}(u,t)\le1+\max(0,4-\operatorname{rank}A_u-\operatorname{rank}C_t)\le3.
\]

In particular all three graphs have diameter at most three after deleting **any two** vertices. If \(C_tA_u=0\) and the endpoint ranks sum to three, then \(\operatorname{im}A_u=\ker C_t\). The intermediate vertices on two-edge paths from \(u\) to \(t\) are exactly the crossing set of this subspace, so their distinct middle-factor lines must be dependent. [Lean proof of two-step span growth](ReachableImages.lean)

## Quantitative crossing inequality

Put \(m=|D_U|\), \(a_t=\pi_{X/U}A_t\), and \(c_t=C_t|_U\) for the crossing terms. Define

\[
p=\dim\operatorname{span}\{B_t\otimes c_t:t\in D_U\},\qquad
q=\dim\operatorname{span}\{a_t\otimes B_t:t\in D_U\}.
\]

The crossing terms serve the \(U\) diagonal block in at most \(p\) products: take a basis of pairs from the displayed list and absorb their expansion coefficients into the first factors. The other diagonal block uses at most \(q\) products by the same argument on its last factors. The \(r-m\) other terms serve at most one block each. Moreover the off-diagonal tensor is zero in both flattenings, so \(p+\dim\operatorname{span}\{a_t\}\le m\) and \(q+\dim\operatorname{span}\{c_t\}\le m\). Together these inequalities give

\[
23\le r-m+p+q\le r+m-\dim\operatorname{span}\{a_t\}-\dim\operatorname{span}\{c_t\}.
\]

A 22-product formula with exactly three terms crossing a line or plane must therefore have all three projected first factors proportional and all three restricted last factors proportional. Its three distinct middle-factor lines span a two-dimensional space. [Lean pair refactorization and rank budgets](CrossingRanks.lean)

## Testing all complex subspaces of a rational candidate

For a line \(U\), any nonzero image of \(A_t\) contained in \(U\) determines \(U\) itself. Otherwise retain all constraints \(C_t(U)=0\) that held at the original line. Their common kernel has dimension at least one and is defined over \(\mathbb Q\). The span of its defining coefficient rows has rank zero, one or two. Choose a coordinate line when the rank is zero, any rational line in a row kernel when the rank is one, and the intersection of the two independent row kernels when the rank is two. At this rational representative the crossing set is contained in the original one, so independence persists. The plane case follows by passing to annihilators and exchanging the transposed endpoint factors. Enumerating these representatives tests every possible independent crossing set witness, even on nonrational subspaces. There are \(O(r^2)\) representatives per axis. [Exact checker and its corpus input format](subspace_cuts.py)

The checker detects an empty crossing set in the matrix-unit 27-product formula. In a separate 27-product integer control the 24-column infinitesimal stabilizer test had full rank and the line \(\langle e_0\rangle\) still had an empty crossing set. All 729 coefficients of both controls were checked. The second control can be reproduced by the elementary changes of basis below, with indices starting at zero.

For each matrix-unit term \((i,j,k)\), replace the three factors by \((E_{ij}Q_i^{-1},\ Q_iE_{jk}R_i^{-1},\ R_i E_{ki})\). Take \(Q_0=R_0=I\), and take

\[
Q_1=\begin{pmatrix}1&1&0\\0&1&1\\0&1&2\end{pmatrix},\quad Q_2=\begin{pmatrix}1&0&2\\0&2&1\\0&1&1\end{pmatrix},\quad
R_1=\begin{pmatrix}1&0&0\\1&1&1\\-1&1&2\end{pmatrix},\quad R_2=\begin{pmatrix}1&0&0\\1&1&-1\\1&-1&2\end{pmatrix}.
\]

The three terms with \(j=k=0\) have the same middle factor. Within just these terms replace \(A_l\) by \(\sum_iA_iH_{il}\) and \(C_l\) by \(\sum_i(H^{-1})_{li}C_i\), with \(H=\left(\begin{smallmatrix}1&1&1\\0&1&1\\0&0&1\end{smallmatrix}\right)\). This change preserves their total tensor.

## Closed orbits and simultaneous filtrations

Consider the affine variety of ordered lists of at most 22 rank-one or zero tensors whose sum is the multiplication tensor, padding shorter formulas with zero slots. Every orbit of \(G=\mathrm{PGL}_3^3\) inside this variety has dimension 24 by the [pointwise stabilizer theorem](pointwise-stabilizer.md). Every orbit in the boundary of an algebraic group orbit has smaller dimension. Since the variety is closed, every such orbit is closed even in the ambient space of ordered tensors.

Here is a direct support consequence. In any three index bases, assign integer weights \(p_i,q_j,s_k\) and scale the index vectors by powers of a parameter according to these weights. For each term the lowest exponent is the sum of the least weights of its three nonzero factors, taken entrywise. The possible entry weights are \(p_i-q_j\), \(q_j-s_k\) and \(s_k-p_i\), respectively. If every term's lowest exponent is nonnegative, every tensor has a finite limit at zero. Each limit is zero or a fixed rank-one tensor, and the sum is still multiplication. A noncentral grading would give a nontrivial pointwise symmetry of this limit, which is impossible at length 22 or less. Hence some term has a negative exponent for every noncentral grading. Equivalently, in every three index bases the convex hull of the support weights contains zero in the interior of the six-dimensional relative weight space. The integral grading test suffices because the defining inequalities are rational.

Lean 4.19 checked the rectangular restrictions, the overlap bound and the independent-separator theorem. The passage to graph connectivity, the closed-orbit argument and the exterior rectangular rank input are specified above. A strongly connected candidate satisfying every cut condition can still fail the 729 coefficient identities. The unrestricted 22-versus-23 question remains open here.
