# A rank certificate for exact matrix multiplication

For any proposed list of triples of square coefficient matrices over a field, let `D`, `U`, `V` and `K` be the matrices in [the mixed block identity](structural-defect.md). Set

\[
E=I-VDU,\qquad K=D-DUVD.
\]

The entries of the \(n^3\)-square matrix \(E\) are exactly the coefficient errors, with the six indices rearranged. For arbitrary triples and any axis rank sum,

\[
\operatorname{rank}K+n^3
=\sum_i\operatorname{rank}(A_i)+\operatorname{rank}E.
\]

To see this, consider \(g=DU\) with codomain \(\mathrm{im}\,D\) and \(p=V\) restricted to that image. The maps \(p\) and \(g\) identify the fixed spaces of \(gp\) and \(pg\). The image of \(I-gp\) on \(\mathrm{im}\,D\) is the image of \(K\), and \(I-pg=E\). Rank–nullity proves the identity. Thus the single condition \(\operatorname{rank}K+n^3=\sum_i\operatorname{rank}(A_i)\) is necessary and sufficient for an exact formula. This also gives the value of the rank error of an inexact candidate. [Lean proof](DefectConverse.lean)

## Building a saturated formula

An axis is saturated when the sum of its matrix ranks equals \(n^3\). For a proposed saturated list, all coefficient identities follow if and only if every pair obeys

\[
A_i B_j C_i A_j=\delta_{ij}A_i.
\]

In particular, one can construct a rational 22-product formula with saturated first axis by finding five rank-two terms and seventeen rank-one terms that together satisfy these pairwise identities. The previous rank signature theorem proves that every saturated 22-product formula with nonzero terms has exactly those ranks on that axis. The existence of such a packing and the unrestricted rank-22 question both remain open here.

## Five compatible terms that cannot be completed

[FiveMixedTerms.lean](FiveMixedTerms.lean) gives five explicit rational triples with entries in \(\{0,1,-1\}\). All fifteen coefficient matrices have rank two, and all twenty-five pairwise equations hold. Nevertheless this five-term list admits no saturated completion, even with arbitrarily many new terms of arbitrary ranks.

For an added triple \((X,Y,Z)\), the five off-diagonal equations \(A_iYC_iX=0\) imply \(X_{00}Y_{00}=0\). The proof supplies an explicit polynomial combination of eight scalar equations equal to \(Y_{00}^{3}X_{00}^{4}\). Each extra term then contributes zero to coefficient \(A_{00}B_{00}C_{11}\). The original five contribute one, whereas the target coefficient is zero.

Both Lean files were checked with Lean 4.19.0. The printed theorem dependencies are `propext`, `Classical.choice` and `Quot.sound`.

## A bound for arbitrary completions

Let \(S\) be any chosen subset of terms from an exact formula and \(K_S\) its mixed defect. Its entries depend only on the chosen terms. Therefore \(K_S\) is a principal submatrix of the full defect and

\[
n^3+\operatorname{rank}K_S\ \le\ \sum_{\text{all terms }i}\operatorname{rank}(A_i).
\]

This bound holds over any field and at every defect. For the explicit five triples above, the two cyclic choices of first axis yield local defect minors of sizes seven and eight with integer inverses. Consequently, for *every* rational completion by added triples \((a_j,b_j,c_j)\), their rank sums satisfy

\[
\sum_j \operatorname{rank}a_j\ge18,\qquad
\sum_j \operatorname{rank}b_j\ge24,\qquad
\sum_j \operatorname{rank}c_j\ge25.
\]

The first inequality uses the nonextension certificate to exclude equality at seventeen. The other inequalities follow by subtracting the existing rank sum ten from the two whole-formula bounds. A putative 22-term formula containing the five triples could still have seventeen added terms meeting all three budgets. [General proof](PartialDefect.lean) · [Verified minors and rank budgets](FiveTermBudgets.lean)
