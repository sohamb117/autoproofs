# A finite binary cover of all rational formulas with at most 22 products

Every rational expression for ordinary \(3\times3\) matrix multiplication with at most 22 products determines a member of the finite family below. The family records binary points and binary subspaces in 17 polynomial degrees. Its tests use linear algebra over \(\mathbf F_2\), polynomial multiplication over that field, and the fixed multiplication tensor. They impose conditions even when several labels have the same reduction, a pair span loses dimension on reduction, or all three physical rank sums exceed 27. There is no bound on rational coefficient height or dyadic pole order.

This is a **necessary finite cover**, not an enumeration of rational algorithms. A rational formula with repeated or redundant terms is covered without changing any of its nonzero terms. There is a stronger test for a minimal formula.

## The finite objects

Fix the usual three nine-dimensional coefficient spaces \(A,B,C\) and matrix-unit coordinates. Write \(T\) for the binary multiplication tensor. For \(d=(d_A,d_B,d_C)\), let \(S_d\) be the vector space of polynomials multihomogeneous of degree \(d\) in three groups of nine variables. Use genuine homogeneous polynomials over \(\mathbf F_2\); polynomial multiplication does not replace a square by a linear monomial.

1. Choose \(9\le r\le22\) and \(r\) labelled triples \(p_i=(a_i,b_i,c_i)\) of nonzero binary nine-vectors. Repetitions are allowed. Zero products of an original expression can be omitted and reinserted at their original labels.
2. Use the downward-closed set \(D=\{d:0\le d_j\le2,\ d_A+d_B+d_C\le3\}\). For every subset \(J\subseteq[r]\) and every \(d\in D\), choose a binary subspace \(I_d(J)\subseteq S_d\). Put \(h_d(J)=\operatorname{codim} I_d(J)\). The largest ambient dimension is \(\dim S_{111}=729\), and \(\dim S_{210}=405\). Coefficients and annihilator pairings use the ordinary monomial basis.
3. Keep exactly the patterns satisfying the tests below. One literal enumeration takes the point triples in lexicographic order and the subspaces in reduced row-echelon form, rejecting a pattern as soon as a test on its assigned objects fails. There are at most
\[
 511^{3r}\,2^{\,2^r\sum_{d\in D}(\dim S_d)^2}
\]
candidate lists for fixed \(r\). This loose bound follows by padding each subspace basis to a square matrix with zero rows. It is not a proposed brute-force running time. Label relabelling can be factored out.

**Dimensions and labels.** Set \(I_d(\varnothing)=S_d\). Set \(I_d(\{i\})=\ker(f\mapsto f(p_i))\). For \(J\subseteq K\), require \(I_d(K)\subseteq I_d(J)\), and \(h_d(J)\le h_d(K)\le h_d(J)+|K\setminus J|\). Require
\[
 h_d(J\cup K)+h_d(J\cap K)\le h_d(J)+h_d(K),\qquad
 h_d(J)\le h_{d+e}(J)\quad(d+e\in D).
\]
In particular every \(I_d(J)\) vanishes on every binary point labelled by \(J\). The full-label values for \(100,010,001\) equal nine by the three flattenings of multiplication. These conditions allow the original rational evaluation ranks to be smaller than \(|J|\).

**Products across subsets.** For any subsets, including overlapping ones, require
\[
 \boxed{ I_d(J)\, I_e(K)\ \subseteq\ I_{d+e}(J\cup K) \quad(d,e,d+e\in D).}
\]
The left side is the linear span of products of polynomial basis elements from the two indicated subspaces. Taking \(K=\varnothing\) gives multiplication by the entire polynomial space. Taking two different singletons keeps information about distinct labels even when their binary points coincide.

**The target.** Require \(I_{111}([r])\subseteq T^\perp\) for the coefficient pairing. Require also that the annihilator of each full-label pair space \(I_{110},I_{101},I_{011}\) contain all nine corresponding slices of \(T\). These pair tests follow from the product and trilinear tests and can be applied first.

**Minimal formulas.** To cover all shortest formulas one can additionally require \(h_d(J)=|J|\) for every \(J\) whenever at least two components of \(d\) are positive. This includes the three pair degrees, all six permutations of \(210\), and \(111\). Consequently the 22-point minimal search has known subspace dimensions at every mixed degree on every subset. The general family uses the weaker dimensions above and covers nonminimal expressions as well.

## Why every rational formula occurs

Choose the local ring \(O=\mathbf Z_{(2)}\) with fraction field \(\mathbf Q\) and residue field \(k=\mathbf F_2\). In each of the three rational factors of each nonzero term divide by a coordinate of least dyadic valuation. This gives primitive vectors in \(O^9\), each having a unit coordinate. Keep the scalar product of the three removed factors in a separate rational weight \(\lambda_i\). Thus all point triples reduce to nonzero binary triples. The weights need not be integral.

For degree \(d\) and labels \(J\), evaluate the monomial basis at these primitive rational triples to obtain an integral matrix
\[
 E_d(J): O^{\dim S_d}\longrightarrow O^J.
\]
Define \(I_d(J)\) to be the **image of the integral kernel under coefficient reduction**. Its dimension can be proved without assuming the reduced evaluation matrix retains rank. In Smith normal form over the discrete valuation ring, an evaluation matrix with rational rank \(h\) has exactly \(h\) nonzero diagonal entries. The kernel consists of the free coordinates after those entries. The two basis changes are invertible over \(O\) and stay invertible modulo two, so its kernel image has binary codimension exactly \(h\), even if all nonzero diagonal entries are divisible by two. Reduction of an individual primitive point evaluation has the full singleton kernel: some monomial at the point is a unit, so one can correct any lift of a vanishing binary polynomial by a multiple of that monomial divisible by two.

Nesting is inherited from data on subsets. Submodularity is the dimension inequality for spans of the rational evaluation rows, and adding one row increases rank by at most one. For monotonicity as the degree increases, choose a rational linear form in the added variables nonzero at every listed point. Multiplying by it scales each evaluation row coordinate by a nonzero scalar and injects the old evaluation image into the new one. Iterate for any degree increment. The full rational first-factor lists span their nine-spaces because the multiplication tensor has nine independent slices on each axis. This also gives \(r\ge9\).

For the boxed condition, lift a polynomial in \(I_d(J)\) to one vanishing on every member of \(J\); further zeros are harmless. Independently lift a polynomial in \(I_e(K)\) to one vanishing on \(K\). Their product vanishes on the union, and its reduction is the required product. For the target test, a trilinear polynomial vanishing on all rational labels pairs to zero with the exact sum weighted by the \(\lambda_i\). The target itself has integral matrix-unit coefficients. Hence its pairing with the reduced polynomial remains zero. This argument never reduces the individual rational weights.

In a minimal formula each list of paired factor tensors is rationally independent: a dependence would allow one pair to be expressed through the others and its opposite factor to be distributed among them, deleting a product. Every subset of that pair list is independent. The degree-monotonicity argument now proves the asserted full ranks at higher mixed degrees.

## Two exclusions the cover already makes

Let \(P_{BC}\) be the span of the explicit binary pairs \(b_i\otimes c_i\), and let \(M_{BC}\) be the fixed nine-dimensional space of multiplication slices. Then
\[
 1\le\dim(P_{BC}+M_{BC})-\dim P_{BC}
 \le h_{011}([r])-\dim P_{BC}\le r-\dim P_{BC}.
\]
Indeed \(P_{BC}+M_{BC}\subseteq I_{011}([r])^\perp\). The first inequality uses Tomar's binary rank 23: if \(P_{BC}\) contained all slices, their coefficients in the given spanning pairs would assemble a binary formula with at most \(r\le22\) products. Thus every actual rational formula loses at least one **pair-span dimension on every axis pair**, even in the nonminimal case. The same calculation rejects any point list for which one of the three sums has dimension greater than \(r\). [Tomar, Theorem 1.1](https://arxiv.org/abs/2610.11823v3)

For a local example, suppose two labels reduce to the same triple \(p=(a,b,c)\). Their trilinear space \(I_{111}(\{i,j\})^\perp\) lies in
\[
 A\otimes b\otimes c\; +\; a\otimes B\otimes c\; +\; a\otimes b\otimes C.
\]
Indeed multiply a first linear form vanishing at label \(i\) by a second-axis form vanishing at label \(j\), then by an arbitrary third form. The boxed test kills all these monomials on the two-label space. Repeat on the other two pairs of axes. In bases starting with \(a,b,c\), the remaining basis tensors have at most one index away from the first coordinate, as displayed. For a minimal formula the two-label annihilator has dimension two and contains \(p\). For example the putative two-space spanned by \(e_0e_0e_0\) and \(e_1e_1e_1\) is impossible for a collision at \(e_0e_0e_0\), even though its dimension is correct and it contains the observed point. The same argument puts a pair of coincident projections in the affine tangent space of the corresponding two-factor Segre variety at degree \(110\).

## What survives the finite test

Passing these tests does not produce a rational lift. Even subset dimension data encode field-sensitive representability. For example, the seven nonzero vectors of \(\mathbf F_2^3\) give a Fano-plane matroid. Their ranks and polynomial evaluation kernels over \(\mathbf F_2\) satisfy the subset and product axioms. A rational list with the same first-axis ranks on every subset would represent that matroid. To see the obstruction, normalize three independent vectors to \(e_1,e_2,e_3\) and two others to \(e_1+e_2,e_1+e_3\). Two incidences force the seventh direction to be \(e_1+e_2+e_3\), then the sixth to be \(e_2+e_3\). But the determinant of the three pairwise sums is \(-2\) over the rationals, while those directions are dependent over \(\mathbf F_2\). This example concerns the incidence axioms; it does not purport to satisfy the three-by-three multiplication target.

The covering proof is elementary over \(O\); multigraded border apolarity provides related necessary tests for tensor border rank. Here retaining every labelled subset and cross-subset product also records coincident binary points without requiring the special homogeneous ideal to be saturated. The 17-degree truncation is deliberate. Deciding whether some pattern lifts to rational triples with the prescribed evaluations and rational weights realizing all 729 coefficients is still open. No enumeration of this entire family or exclusion of all its members is claimed. [Buczyńska and Buczyński, multigraded apolarity](https://arxiv.org/abs/1910.01944) · [Conner, Harper and Landsberg, low-degree tests](https://arxiv.org/abs/1911.07981)
